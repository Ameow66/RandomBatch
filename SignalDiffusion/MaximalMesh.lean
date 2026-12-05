module

public import SignalDiffusion.RoundedCrossing

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- A maximal version of the localized energy inequality. Stop adding
increments as soon as the partial sum reaches the threshold. This decision
only uses the Brownian path through the current grid point. -/
theorem Coupling.maximal_mesh_tail {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    (l : ℕ) {h δ η : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hδ : 0 ≤ δ) (hη : 0 < η)
    (a : ℕ → Ω → ℝ) (hm : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (a j)) :
    let W := sys.driver.noise i c
    let S (v : ℕ) (ω : Ω) := ∑ j ∈ range v, a j ω*
      (W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω)
    P.real {ω | ∃ v ≤ l, η ≤ |S v ω|} ≤ P.real {ω | δ < h*∑ j ∈ range l, (a j ω)^2} +
      exp (gaussianMomentConstant 0*((l:ℝ)*h))*gaussianMomentConstant 0*δ/η^2 := by
  classical
  intro W S
  let t (j : ℕ) := (j:ℝ)*h
  have monoT : Monotone t := fun j k hjk => mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hh.le
  let G (j : ℕ) (ω : Ω) := W (t (j+1)).toNNReal ω-W (t j).toNNReal ω
  have hmW {j n : ℕ} (hj : j ≤ n) : Measurable[sys.filtration (t n)] (W (t j).toNNReal) :=
    (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp
      ((sys.brownian_adapted i).measurable_le (monoT hj))
  have hmS {v j : ℕ} (hv : v ≤ j) (hj : j < l) : Measurable[sys.filtration (t j)] (S v) := by
    apply Finset.measurable_fun_sum
    intro k hk
    have hkj := (Finset.mem_range.mp hk).trans_le hv
    exact ((hm k (hkj.trans hj)).mono (sys.filtration.mono (monoT hkj.le)) le_rfl).mul
      ((hmW hkj).sub (hmW hkj.le))
  let B (j : ℕ) := {ω | ∀ v ≤ j, |S v ω| < η}
  let b (j : ℕ) := (B j).indicator (a j)
  have hb (j : ℕ) (hj : j < l) : Measurable[sys.filtration (t j)] (b j) := by
    apply (hm j hj).indicator
    change MeasurableSet[sys.filtration (t j)] {ω | ∀ v ≤ j, |S v ω| < η}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro v
    exact MeasurableSet.iInter fun hv => measurableSet_lt (continuous_abs.measurable.comp (hmS hv hj)) measurable_const
  have tail := sys.mesh_energy_tail i c l hh hh' hδ hη b hb
  have hit {ω : Ω} (H : ∃ v ≤ l, η ≤ |S v ω|) :
      η ≤ |∑ j ∈ range l, b j ω*G j ω| := by
    have existsHit : ∃ v, η ≤ |S v ω| := by obtain ⟨v,_,hv⟩ := H; exact ⟨v,hv⟩
    let v := Nat.find existsHit
    have hv : η ≤ |S v ω| := Nat.find_spec existsHit
    have hvl : v ≤ l := by obtain ⟨u,hu,hu'⟩ := H; exact (Nat.find_min' existsHit hu').trans hu
    have eq (j : ℕ) : b j ω*G j ω = if j < v then a j ω*G j ω else 0 := by
      by_cases hj : j < v
      · have hbω : ω ∈ B j := fun u hu => lt_of_not_ge (Nat.find_min existsHit (hu.trans_lt hj))
        simp [b,indicator_of_mem hbω,hj]
      · have hbω : ω ∉ B j := fun z => hv.not_gt (z v (le_of_not_gt hj))
        simp [b,indicator_of_notMem hbω,hj]
    simp only [eq,sum_before_index _ hvl]
    exact hv
  have hsub : {ω | ∃ v ≤ l, η ≤ |S v ω|} ⊆ {ω | η ≤ |∑ j ∈ range l, b j ω*G j ω|} := fun _ hω => hit hω
  apply (measureReal_mono (μ := P) hsub).trans
  apply tail.trans
  apply add_le_add_left
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  apply (show δ < h*∑ j ∈ range l, (b j ω)^2 from hω).trans_le
  apply mul_le_mul_of_nonneg_left _ hh.le
  exact sum_le_sum fun j _ => by by_cases hj : ω ∈ B j <;> simp [b,hj,sq_nonneg]

/-- Energy convergence controls a sum read at any random grid index, even
when the index depends on all future observations. -/
theorem Coupling.random_prefix_energy {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {l : ℕ → ℕ} {h : ℕ → ℝ} (a : ℕ → ℕ → Ω → ℝ) (J : ℕ → Ω → ℕ)
    (hJ : ∀ n ω, J n ω ≤ l n)
    (mesh : ∀ᶠ n in atTop, 0 < h n ∧ h n ≤ 1 ∧ (l n : ℝ)*h n ≤ T)
    (hm : ∀ n j, j < l n → Measurable[sys.filtration ((j:ℝ)*h n)] (a n j))
    (energy : TendstoInMeasure P (fun n ω => h n*∑ j ∈ range (l n), (a n j ω)^2) atTop (fun _ => 0)) :
    let W := sys.driver.noise i c
    TendstoInMeasure P (fun n ω => ∑ j ∈ range (J n ω), a n j ω*
      (W (((j+1:ℕ):ℝ)*h n).toNNReal ω - W ((j:ℝ)*h n).toNNReal ω)) atTop (fun _ => 0) := by
  intro W
  let C := gaussianMomentConstant 0
  have hC : 0 ≤ C := gaussianMomentConstant_nonneg 0
  let B := exp (C*T)*C
  have hB : 0 ≤ B := mul_nonneg (exp_pos _).le hC
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro η hη
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/2*η^2)/(B+1)
  have hδ : 0 < δ := div_pos (mul_pos (half_pos hε) (sq_pos_of_pos hη)) (by linarith)
  have hsmall : B*δ/η^2 ≤ ε/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hη)).mpr
    calc B*δ ≤ (B+1)*δ := by gcongr; linarith
         _ = _ := by dsimp [δ]; field_simp
  have hg := (tendstoInMeasure_iff_measureReal_norm.mp energy δ hδ).eventually_lt_const (half_pos hε)
  filter_upwards [mesh,hg] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  simp only [sub_zero,Real.norm_eq_abs] at hn' ⊢
  have hi := sys.maximal_mesh_tail i c (l n) hn.1 hn.2.1 hδ.le hη (a n) (hm n)
  have hsub : {ω | η ≤ |∑ j ∈ range (J n ω), a n j ω*
      (W (((j+1:ℕ):ℝ)*h n).toNNReal ω-W ((j:ℝ)*h n).toNNReal ω)|} ⊆
      {ω | ∃ v ≤ l n, η ≤ |∑ j ∈ range v, a n j ω*
      (W (((j+1:ℕ):ℝ)*h n).toNNReal ω-W ((j:ℝ)*h n).toNNReal ω)|} :=
    fun ω hw => ⟨J n ω,hJ n ω,hw⟩
  apply ((measureReal_mono (μ := P) hsub).trans hi).trans_lt
  have hbad : P.real {ω | δ < h n * ∑ j ∈ range (l n), (a n j ω)^2} < ε/2 :=
    lt_of_le_of_lt (measureReal_mono (s₁ := {ω | δ < h n * ∑ j ∈ range (l n), (a n j ω)^2})
      fun ω hw => (show δ < h n * ∑ j ∈ range (l n), (a n j ω)^2 from hw).le.trans (le_abs_self _)) hn'
  have hcoef : exp (C*((l n:ℝ)*h n))*C ≤ B :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn.2.2 hC)) hC
  have hrem := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ.le) (sq_nonneg η)).trans hsmall
  linarith only [hbad,hrem]

end SignalDiffusion
