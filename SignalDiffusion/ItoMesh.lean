module

public import SignalDiffusion.GaussianUpdate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal BigOperators
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Coordinate form of a one-step Itô estimate for the actual filtration and
Brownian increment in the particle system. -/
theorem Coupling.coordinate_update {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (hcell : t-r ≤ 1) {U V : Ω → ℝ}
    (hm : Measurable[sys.filtration r] (fun ω => (U ω,V ω)))
    (hU : Integrable (fun ω => |U ω|^(k+2)) P) (hV : Integrable (fun ω => |V ω|^(k+2)) P) :
    let G := fun ω => sys.driver.noise i c t.toNNReal ω - sys.driver.noise i c r.toNNReal ω
    Integrable (fun ω => |U ω+V ω*G ω|^(k+2)) P ∧
      (∫ ω, |U ω+V ω*G ω|^(k+2) ∂P) ≤ (∫ ω, |U ω|^(k+2) ∂P) +
        (t-r) * ((∫ ω, |U ω|^(k+2) ∂P)+(∫ ω, |V ω|^(k+2) ∂P)) * gaussianMomentConstant k := by
  let Δ := fun ω => sys.driver.brownian i t ω - sys.driver.brownian i r ω
  let G := fun ω => sys.driver.noise i c t.toNNReal ω - sys.driver.noise i c r.toNNReal ω
  let h : ℝ≥0 := ⟨t-r,sub_nonneg.mpr hrt⟩
  have hl := (sys.law.brownian_coordinates i c).toIsPreBrownianReal.hasLaw_sub t.toNNReal r.toNNReal
  have he : nndist (t.toNNReal : ℝ) (r.toNNReal : ℝ) = h := by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ (hr.trans hrt)]
    exact abs_of_nonneg (sub_nonneg.mpr hrt)
  have hl' : HasLaw G (gaussianReal 0 h) P :=
    (congrArg (fun v => HasLaw G (gaussianReal 0 v) P) he).mp hl
  have hi : IndepFun (fun ω => (U ω,V ω)) Δ P :=
    indep_of_indep_of_le_left (sys.increments i r t hr hrt) hm.comap_le
  have hproj := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable
  have hpair : IndepFun (fun ω => (U ω,V ω)) G P := hi.comp measurable_id hproj
  exact gaussian_update k even (h := h) (by exact_mod_cast hcell)
    (hm.mono (sys.filtration.le _) le_rfl).aemeasurable hl' hpair hU hV

/-- Discrete Grönwall for a predictable Brownian sum. The accumulated
coefficient moments are multiplied by exp(C T), independently of mesh size. -/
theorem mesh_moment_iteration {F V : ℕ → ℝ} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hV : ∀ j, 0 ≤ V j) (hzero : F 0 = 0)
    (l : ℕ) (step : ∀ j < l, F (j+1) ≤ F j + h*(F j+V j)*a) :
    F l ≤ Real.exp (a*((l:ℝ)*h)) * (a*h) * ∑ j ∈ range l, V j := by
  induction l with
  | zero => simp [hzero]
  | succ l ih =>
    have ih := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    let x := a*h
    have hx : 0 ≤ x := mul_nonneg ha hh
    have h₀ : 0 ≤ ∑ j ∈ range l, V j := sum_nonneg fun j _ => hV j
    have hE : 1 ≤ Real.exp (a*((l:ℝ)*h)) := Real.one_le_exp (by positivity)
    have hE' : 1 ≤ Real.exp (a*((l:ℝ)*h))*Real.exp x :=
      one_le_mul_of_one_le_of_one_le hE (Real.one_le_exp hx)
    have hs := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+x by positivity)
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
      (show 0 ≤ Real.exp (a*((l:ℝ)*h)) * (a*h) * ∑ j ∈ range l, V j by positivity)
    have hlast := mul_le_mul_of_nonneg_right hE' (mul_nonneg hx (hV l))
    rw [sum_range_succ,Nat.cast_succ,show a*(((l:ℝ)+1)*h) = a*((l:ℝ)*h)+x by dsimp [x]; ring,Real.exp_add]
    dsimp [x] at *
    linarith only [step l (Nat.lt_succ_self l),hs,hm,hlast]

/-- The high-moment bound for a predictable Brownian sum on a finite mesh.
It applies to stopped and clipped integrands as soon as their left endpoint
values are measurable in the past. -/
theorem Coupling.predictable_mesh_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    (l : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (a : ℕ → Ω → ℝ)
    (hm : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (a j))
    (hmom : ∀ j < l, Integrable (fun ω => |a j ω|^(k+2)) P) :
    let W := sys.driver.noise i c
    let M (n : ℕ) (ω : Ω) := ∑ j ∈ range n, a j ω *
      (W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω)
    Integrable (fun ω => |M l ω|^(k+2)) P ∧
      (∫ ω, |M l ω|^(k+2) ∂P) ≤
      Real.exp (gaussianMomentConstant k*((l:ℝ)*h))*(gaussianMomentConstant k*h)*
        ∑ j ∈ range l, ∫ ω, |a j ω|^(k+2) ∂P := by
  intro W M
  let time (j : ℕ) := (j:ℝ)*h
  have inc : Monotone time := fun j n hj => mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh
  have measW (j n : ℕ) (hj : j ≤ n) :
      Measurable[sys.filtration (time n)] (W (time j).toNNReal) :=
    (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp
      ((sys.brownian_adapted i).measurable_le (inc hj))
  have measM (n : ℕ) (hn : n ≤ l) : Measurable[sys.filtration (time n)] (M n) := by
    apply Finset.measurable_fun_sum
    intro j hj
    have hlt := mem_range.mp hj
    exact ((hm j (hlt.trans_le hn)).mono (sys.filtration.mono (inc hlt.le)) le_rfl).mul
      ((measW (j+1) n hlt).sub (measW j n hlt.le))
  have hstep (n : ℕ) (hn : n < l) (hint : Integrable (fun ω => |M n ω|^(k+2)) P) :=
    sys.coordinate_update i c k even (r := time n) (t := time (n+1)) (by dsimp [time]; positivity)
      (inc n.le_succ) (by dsimp [time]; push_cast; linarith)
      ((measM n hn.le).prodMk (hm n hn)) hint (hmom n hn)
  have eq (n : ℕ) (ω : Ω) : M (n+1) ω = M n ω + a n ω *
      (W (time (n+1)).toNNReal ω - W (time n).toNNReal ω) := Finset.sum_range_succ _ _
  have hInt : ∀ n ≤ l, Integrable (fun ω => |M n ω|^(k+2)) P := by
    intro n hn
    induction n with
    | zero => simp [M]
    | succ n ih =>
      simp_rw [eq]
      exact (hstep n hn (ih (Nat.le_of_succ_le hn))).1
  refine ⟨hInt l le_rfl,?_⟩
  apply mesh_moment_iteration (F := fun n => ∫ ω, |M n ω|^(k+2) ∂P)
    (gaussianMomentConstant_nonneg k) hh (fun _ => integral_nonneg fun _ => by positivity) (by simp [M])
  intro n hn
  have htime : time (n+1) - time n = h := by dsimp [time]; push_cast; ring
  simp_rw [eq n]
  exact htime ▸ (hstep n hn (hInt n hn.le)).2

end SignalDiffusion
