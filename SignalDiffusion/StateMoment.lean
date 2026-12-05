module

public import SignalDiffusion.GridTrajectory
public import SignalDiffusion.JointMoment

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

def statePower {d : ℕ} (q : ℕ) (x : Space d) : ℝ := 1+∑ c, |x c|^q

theorem statePower_one_le {d : ℕ} (q : ℕ) (x : Space d) : 1 ≤ statePower q x :=
  le_add_of_nonneg_right (sum_nonneg fun c _ => pow_nonneg (abs_nonneg (x c)) q)

theorem statePower_continuous {d : ℕ} (q : ℕ) : Continuous (statePower (d := d) q) :=
  continuous_const.add (continuous_finsetSum _ fun c _ => (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.abs.pow q)

theorem statePower_coord {d : ℕ} (q : ℕ) (x : Space d) (c : Fin d) : |x c|^q ≤ statePower q x :=
  (single_le_sum (fun j _ => pow_nonneg (abs_nonneg (x j)) q) (mem_univ c)).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial Lyapunov estimate on a finite mesh, with a different
deterministic growth coefficient in every cell. -/
theorem Coupling.state_mesh_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (k : ℕ) (even : Even (k+2))
    (l : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (Z : ℕ → Ω → Space d)
    (b : ℕ → Ω → ℝ) (g : ℕ → ℝ)
    (hz : ∀ j ≤ l, Measurable[sys.filtration ((j:ℝ)*h)] (Z j))
    (hb : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (b j))
    (step : ∀ j < l, ∀ ω, Z (j+1) ω = Z j ω+b j ω •
      (sys.driver.brownian i (((j+1:ℕ):ℝ)*h) ω - sys.driver.brownian i ((j:ℝ)*h) ω))
    (growth : ∀ j < l, ∀ ω, |b j ω|^(k+2) ≤ g j*statePower (k+2) (Z j ω))
    (initial : Integrable (fun ω => statePower (k+2) (Z 0 ω)) P) :
    Integrable (fun ω => statePower (k+2) (Z l ω)) P ∧
    (∫ ω, statePower (k+2) (Z l ω) ∂P) ≤ (∫ ω, statePower (k+2) (Z 0 ω) ∂P)*
      exp (gaussianMomentConstant k*((l:ℝ)*h+(d:ℝ)*(h*∑ j ∈ range l, g j))) := by
  let q := k+2
  let F (j : ℕ) := ∫ ω, statePower q (Z j ω) ∂P
  let C := gaussianMomentConstant k
  have hC : 0 ≤ C := gaussianMomentConstant_nonneg k
  let t (j : ℕ) := (j:ℝ)*h
  have hmZ (j : ℕ) (hj : j ≤ l) (c : Fin d) : Measurable[sys.filtration (t j)] (fun ω => Z j ω c) :=
    (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp (hz j hj)
  have hF (j : ℕ) : 0 ≤ F j := integral_nonneg fun ω => zero_le_one.trans (statePower_one_le _ _)
  have coordInt {j : ℕ} (hj : j ≤ l) (hi : Integrable (fun ω => statePower q (Z j ω)) P)
      (c : Fin d) : Integrable (fun ω => |Z j ω c|^q) P := by
    apply hi.mono' ((continuous_abs.measurable.comp ((hmZ j hj c).mono (sys.filtration.le _) le_rfl)).pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖|Z j ω c|^q‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact statePower_coord q (Z j ω) c
  have integrals (j : ℕ) (hi : ∀ c : Fin d, Integrable (fun ω => |Z j ω c|^q) P) :
      F j = 1+∑ c, ∫ ω, |Z j ω c|^q ∂P := by
    dsimp only [F,statePower]
    rw [integral_add (integrable_const 1) (integrable_finsetSum _ (fun c _ => hi c)),integral_const,
      probReal_univ,one_smul,integral_finsetSum _ (fun c _ => hi c)]
  let U (j : ℕ) := C*((j:ℝ)*h+(d:ℝ)*(h*∑ v ∈ range j, g v))
  suffices hhj : ∀ j ≤ l, Integrable (fun ω => statePower q (Z j ω)) P ∧ F j ≤ F 0*exp (U j) from hhj l le_rfl
  intro j hj
  induction j with
  | zero => simpa [U] using (show Integrable (fun ω => statePower q (Z 0 ω)) P ∧ F 0 ≤ F 0 from ⟨initial,le_rfl⟩)
  | succ j ih =>
    have hjl : j < l := hj
    obtain ⟨hint,hprev⟩ := ih hjl.le
    have hc := coordInt hjl.le hint
    have himp := hint.const_mul (g j)
    have hbi : Integrable (fun ω => |b j ω|^q) P := by
      apply himp.mono' ((continuous_abs.measurable.comp ((hb j hjl).mono (sys.filtration.le _) le_rfl)).pow_const _).aestronglyMeasurable
      exact ae_of_all _ fun ω => by
        change ‖|b j ω|^q‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact growth j hjl ω
    have hav : (∫ ω, |b j ω|^q ∂P) ≤ g j*F j := by
      dsimp only [F]; rw [← integral_const_mul]; exact integral_mono hbi himp (growth j hjl)
    have ht : t (j+1)-t j = h := by dsimp [t]; push_cast; ring
    have one (c : Fin d) : Integrable (fun ω => |Z (j+1) ω c|^q) P ∧
        (∫ ω, |Z (j+1) ω c|^q ∂P) ≤ (∫ ω, |Z j ω c|^q ∂P)+
        h*((∫ ω, |Z j ω c|^q ∂P)+(∫ ω, |b j ω|^q ∂P))*C := by
      have hu := sys.coordinate_update i c k even (r := t j) (t := t (j+1))
        (mul_nonneg (Nat.cast_nonneg _) hh) (by linarith) (ht ▸ hh') ((hmZ j hjl.le c).prodMk (hb j hjl)) (hc c) hbi
      have eq (ω : Ω) : Z (j+1) ω c = Z j ω c+b j ω*
          (sys.driver.noise i c (t (j+1)).toNNReal ω - sys.driver.noise i c (t j).toNNReal ω) := by
        rw [step j hjl ω]; rfl
      simpa only [eq,ht] using hu
    refine ⟨(integrable_const 1).add (integrable_finsetSum _ (fun c _ => (one c).1)),?_⟩
    have hs := sum_le_sum (s := (univ : Finset (Fin d))) fun c _ => (one c).2
    simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have he := integrals j hc
    have he' := integrals (j+1) fun c => (one c).1
    let b' := C*h*(1+(d:ℝ)*g j)
    have hstep : F (j+1) ≤ F j*(1+b') := by
      have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg d)) (mul_nonneg hC hh)
      have hh₀ : 0 ≤ C*h := mul_nonneg hC hh
      have hsum : (∑ c, ∫ ω, |Z j ω c|^q ∂P) = F j-1 := by linarith only [he]
      rw [hsum] at hs
      dsimp only [b']; nlinarith only [he',hs,hx,hh₀]
    have hU : U j+b' = U (j+1) := by dsimp [U,b']; rw [sum_range_succ]; push_cast; ring
    calc F (j+1) ≤ F j*exp b' := hstep.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp b']) (hF j))
         _ ≤ (F 0*exp (U j))*exp b' := mul_le_mul_of_nonneg_right hprev (exp_pos _).le
         _ = _ := by rw [mul_assoc,← exp_add,hU]

end SignalDiffusion
