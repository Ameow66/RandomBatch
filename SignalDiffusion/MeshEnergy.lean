module

public import SignalDiffusion.ItoMesh

@[expose] public section
noncomputable section
open MeasureTheory Finset Set Filter
open scoped BigOperators ENNReal Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Localize an arbitrary predictable sum by its accumulated squared coefficient.
The coefficients may have arbitrarily large moments, or no finite moments. -/
theorem Coupling.mesh_energy_tail {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    (l : ℕ) {h δ η : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hδ : 0 ≤ δ) (hη : 0 < η)
    (a : ℕ → Ω → ℝ) (hm : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (a j)) :
    let W := sys.driver.noise i c
    let S (ω : Ω) := ∑ j ∈ range l, a j ω *
      (W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω)
    P.real {ω | η ≤ |S ω|} ≤ P.real {ω | δ < h * ∑ j ∈ range l, (a j ω)^2} +
      Real.exp (gaussianMomentConstant 0*((l:ℝ)*h))*gaussianMomentConstant 0*δ / η^2 := by
  classical
  intro W S
  let E (j : ℕ) (ω : Ω) := h * ∑ n ∈ range j, (a n ω)^2
  have monoE (ω : Ω) : Monotone (fun j => E j ω) := by
    apply monotone_nat_of_le_succ
    intro j
    simp only [E,sum_range_succ,mul_add]
    exact le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg _))
  let b (j : ℕ) (ω : Ω) := if E (j+1) ω ≤ δ then a j ω else 0
  have hb (j : ℕ) (hj : j < l) : Measurable[sys.filtration ((j:ℝ)*h)] (b j) := by
    have hEm : Measurable[sys.filtration ((j:ℝ)*h)] (E (j+1)) := by
      apply Measurable.const_mul
      apply Finset.measurable_fun_sum
      intro n hn
      have hnj : n ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hn)
      exact ((hm n (hnj.trans_lt hj)).mono (sys.filtration.mono
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hnj) hh.le)) le_rfl).pow_const 2
    exact (hm j hj).ite (measurableSet_le hEm measurable_const) measurable_const
  have Ebound (j : ℕ) (ω : Ω) : h * ∑ n ∈ range j, (b n ω)^2 ≤ δ := by
    induction j with
    | zero => simpa using hδ
    | succ j ih =>
      by_cases hj : E (j+1) ω ≤ δ
      · have he (n : ℕ) (hn : n ∈ range (j+1)) : b n ω = a n ω :=
          ite_eq_left ((monoE ω (mem_range.mp hn)).trans hj)
        simpa only [sum_congr rfl (fun n hn => congrArg (fun x : ℝ => x^2) (he n hn))] using hj
      · simpa only [sum_range_succ,b,ite_eq_right hj,zero_pow (by decide : 2 ≠ 0),add_zero] using ih
  have hi (j : ℕ) (hj : j < l) : Integrable (fun ω => |b j ω|^(0+2)) P := by
    have hm' : Measurable (b j) := (hb j hj).mono (sys.filtration.le _) le_rfl
    refine (integrable_const (δ/h)).mono' ((continuous_abs.measurable.comp hm').pow_const _).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Nat.zero_add, sq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (b j ω))]
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun n => (b n ω)^2)
      (fun n _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self j))) hh.le).trans (Ebound (j+1) ω)
  let B (ω : Ω) := ∑ j ∈ range l, b j ω *
      (W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω)
  have mesh := sys.predictable_mesh_moment i c 0 (by decide) l hh.le hh' b hb hi
  have he : h * ∑ j ∈ range l, ∫ ω, |b j ω|^(0+2) ∂P ≤ δ := by
    rw [← integral_finsetSum _ (fun j hj => hi j (mem_range.mp hj)),← integral_const_mul]
    apply (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg hh.le
      (sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) _)) (integrable_const δ) ?_).trans_eq
    · simp
    · exact ae_of_all _ fun ω => by simpa only [Nat.zero_add,sq_abs] using Ebound l ω
  have hB : P.real {ω | η ≤ |B ω|} ≤
      Real.exp (gaussianMomentConstant 0*((l:ℝ)*h))*gaussianMomentConstant 0*δ / η^2 := by
    have hsub : {ω | η ≤ |B ω|} ⊆ {ω | η^2 ≤ |B ω|^(0+2)} := fun ω hw => pow_le_pow_left₀ hη.le hw 2
    apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg η)).trans
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg |B ω|) mesh.1 _).trans
    apply mesh.2.trans
    have hC := gaussianMomentConstant_nonneg 0
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he
      (mul_nonneg (Real.exp_pos (gaussianMomentConstant 0*((l:ℝ)*h))).le hC)
  have hsub : {ω | η ≤ |S ω|} ⊆ {ω | δ < E l ω} ∪ {ω | η ≤ |B ω|} := by
    intro ω hw
    by_cases hz : δ < E l ω
    · exact Or.inl hz
    · have hEq : B ω = S ω := sum_congr rfl fun j hj => by
        simp only [b,ite_eq_left ((monoE ω (mem_range.mp hj)).trans (le_of_not_gt hz))]
      exact Or.inr (show η ≤ |B ω| by rw [hEq]; exact hw)
  exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans (add_le_add_right hB _))

/-- Continuity of predictable Brownian sums for convergence in probability
of their time-square energy, uniformly over deterministic meshes of bounded length. -/
theorem Coupling.mesh_energy_tendsto {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {l : ℕ → ℕ} {h : ℕ → ℝ} (a : ℕ → ℕ → Ω → ℝ)
    (mesh : ∀ᶠ n in atTop, 0 < h n ∧ h n ≤ 1 ∧ (l n : ℝ)*h n ≤ T)
    (hm : ∀ n j, j < l n → Measurable[sys.filtration ((j:ℝ)*h n)] (a n j))
    (energy : TendstoInMeasure P (fun n ω => h n * ∑ j ∈ range (l n), (a n j ω)^2)
      atTop (fun _ => 0)) :
    let W := sys.driver.noise i c
    TendstoInMeasure P (fun n ω => ∑ j ∈ range (l n), a n j ω *
      (W (((j+1:ℕ):ℝ)*h n).toNNReal ω - W ((j:ℝ)*h n).toNNReal ω)) atTop (fun _ => 0) := by
  intro W
  let C := gaussianMomentConstant 0
  have hC : 0 ≤ C := gaussianMomentConstant_nonneg 0
  let B := Real.exp (C*T)*C
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le hC
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro η hη
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/2 * η^2)/(B+1)
  have hδ : 0 < δ := div_pos (mul_pos (half_pos hε) (sq_pos_of_pos hη)) (by linarith)
  have hsmall : B*δ/η^2 ≤ ε/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hη)).mpr
    calc B*δ ≤ (B+1)*δ := by gcongr; linarith
         _ = _ := by dsimp only [δ]; field_simp
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp energy δ hδ).eventually_lt_const (half_pos hε)
  filter_upwards [mesh,ht] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  simp only [sub_zero,Real.norm_eq_abs] at hn' ⊢
  have ht' := sys.mesh_energy_tail i c (l n) hn.1 hn.2.1 hδ.le hη (a n) (hm n)
  apply ht'.trans_lt
  have hbad : P.real {ω | δ < h n * ∑ j ∈ range (l n), (a n j ω)^2} < ε/2 :=
    lt_of_le_of_lt (measureReal_mono (s₁ := {ω | δ < h n * ∑ j ∈ range (l n), (a n j ω)^2})
      fun ω hw => (show δ < h n * ∑ j ∈ range (l n), (a n j ω)^2 from hw).le.trans (le_abs_self _)) hn'
  have hcoef : Real.exp (C*((l n:ℝ)*h n))*C ≤ B :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn.2.2 hC)) hC
  have hrem := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ.le) (sq_nonneg η)).trans hsmall
  linarith only [hbad,hrem]

end SignalDiffusion
