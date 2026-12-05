module

public import SignalDiffusion.UniformRows

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
open scoped NNReal
namespace SignalDiffusion
open RBMProof (Space Mollifier)

private theorem integrable_mollifier_sample {d : ℕ} (j : Mollifier d) {K : Space d → ℝ}
    {M : ℝ} (hm : Measurable K) (bound : ∀ z, |K z| ≤ M) (ε : ℝ) (x : Space d) :
    Integrable (fun z => j.weight z*K (x-ε • z)) := by
  have hme : Measurable (fun z => j.weight z*K (x-ε • z)) :=
    j.smooth.continuous.measurable.mul (hm.comp (measurable_const.sub (measurable_const_smul _)))
  apply (j.integrable_weight.mul_const M).mono' hme.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (j.nonneg z)]
    exact mul_le_mul_of_nonneg_left (bound _) (j.nonneg z)

theorem mollify_bounded_lipschitz {d : ℕ} (j : Mollifier d) {K : Space d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (bound : ∀ z, |K z| ≤ M) {L : ℝ≥0} (lip : LipschitzWith L K) (ε : ℝ) :
    (∀ x, |mollify j K ε x| ≤ M) ∧ LipschitzWith L (mollify j K ε) := by
  have hi := integrable_mollifier_sample j lip.continuous.measurable bound ε
  constructor
  · intro x
    refine abs_le.mpr ⟨mollify_lower j hM (fun z => (abs_le.mp (bound z)).1) ε x,?_⟩
    have h := integral_mono (hi x) (j.integrable_weight.mul_const M)
      (fun z => mul_le_mul_of_nonneg_left ((abs_le.mp (bound _)).2) (j.nonneg z))
    simpa only [integral_mul_const,j.mass,one_mul,mollify] using h
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,mollify,mollify,← integral_sub (hi x) (hi y),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have h := integral_mono ((hi x).sub (hi y)).norm (j.integrable_weight.mul_const ((L:ℝ)*dist x y))
      (fun z => by
        change ‖j.weight z*K (x-ε • z)-j.weight z*K (y-ε • z)‖ ≤ _
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (j.nonneg z)]
        apply mul_le_mul_of_nonneg_left _ (j.nonneg z)
        simpa only [Real.dist_eq,dist_sub_right] using lip.dist_le_mul (x-ε • z) (y-ε • z))
    simpa only [Pi.sub_apply,integral_mul_const,j.mass,one_mul] using h

/-- Uniform-in-refresh trajectory estimate directly from the two coupled SDEs
for every bounded globally Lipschitz scalar potential, including nonconstant
ones. No moment rate, row bound or concentration estimate is assumed. -/
theorem lipschitz_reference_rows {response : ℝ → ℝ} {d : ℕ} (u₀ : Space d → ℝ) {K : Space d → ℝ} (j : Mollifier d)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ z, |K z| ≤ M) {L : ℝ≥0} (lip : LipschitzWith L K)
    {ρ β α T : ℝ} (hα : 0 < α) (hwin : max α β < ρ/2) :
    ∃ θ : ℝ, 0 < θ ∧ max α β < θ ∧ ReferenceRowCriterion u₀ K j ρ β θ T response := by
  obtain ⟨θ,hlo,hhi⟩ := exists_between hwin
  have hθ : 0 < θ := hα.trans ((le_max_left α β).trans_lt hlo)
  refine ⟨θ,hθ,hlo,?_⟩
  intro c D γ hc hγ
  let B := M+1
  let V := M^2+1
  have hB : 0 < B := by dsimp [B]; linarith
  have hV : 0 < V := by dsimp [V]; positivity
  have rate := sampling_rate (θ := θ) (v := 0) (b := 0) (ρ := ρ) (by linarith) (by linarith) hγ hc hB hV
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp rate
  refine ⟨L,2,L.coe_nonneg,by norm_num,N₀,?_⟩
  intro N p hN hp hpN _ hg τ _ Ω _ P _ sys _
  let ε := (N:ℝ)^(-β)
  let F := mollify j K ε
  have hF := mollify_bounded_lipschitz j hM bound lip ε
  have hpos : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 1 ≤ Real.log (Real.exp 1*(N:ℝ)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le hpos).ne',Real.log_exp]
    linarith [Real.log_nonneg hpos]
  refine ⟨fun _ => (L:ℝ),fun _ => L.coe_nonneg,fun _ => rfl,fun z h _ => ?_,?_⟩
  · simpa only [dist_eq_norm,Real.norm_eq_abs,add_sub_cancel_left,ε] using hF.2.dist_le_mul (z+h) z
  intro r hr
  have hb (z : Space d) : |F z| ≤ B*Real.log (Real.exp 1*(N:ℝ))*(N:ℝ)^((0:ℝ)) := by
    rw [Real.rpow_zero,mul_one]
    exact (hF.1 z).trans ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right hB.le hlog))
  have hv (x : Space d) : (∫ y, (F (x-y))^2 ∂RBMProof.densityLaw (sys.density r)) ≤
      V*Real.log (Real.exp 1*(N:ℝ))*(N:ℝ)^((0:ℝ)) := by
    let i : Fin N := ⟨0,by omega⟩
    let _ := (sys.marginal i r hr).isProbabilityMeasure_iff.mp inferInstance
    have he := integral_mono_of_nonneg (μ := RBMProof.densityLaw (sys.density r))
      (ae_of_all _ fun y => sq_nonneg (F (x-y))) (integrable_const (M^2))
      (ae_of_all _ fun y => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF.1 (x-y)) 2)
    rw [Real.rpow_zero,mul_one]
    exact (he.trans_eq (by simp)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right hV.le hlog))
  have hbad := hN₀ N hN sys hp hpN hg hr F hF.2.continuous.measurable hb hv
  refine ⟨_,hbad,fun ω _ i => ?_,fun ω hw i => le_of_lt (lt_of_not_ge (fun hi => hw ⟨i,hi⟩))⟩
  have h := rowWeight_apply sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) (fun _ => (L:ℝ)) (sys.reference r ω) i
    (fun _ => (1:ℝ))
  simp only [mul_one] at h
  exact h.le.trans_eq (batchSignal_constant sys.layout hp _ (sys.reference r ω) i L)

theorem uniform_bounded_lipschitz {d : ℕ} (u₀ : Space d → ℝ) {K : Space d → ℝ} (j : Mollifier d)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ z, |K z| ≤ M) {L : ℝ≥0} (lip : LipschitzWith L K)
    {ρ β α T : ℝ} (hT : 0 < T) (hα : 0 < α) (hwin : max α β < ρ/2) :
    UniformTrajectory u₀ K j ρ β α T := by
  obtain ⟨θ,hθ,hwin,rows⟩ := lipschitz_reference_rows (response := expResponse) (T := T) u₀ j hM bound lip hα hwin
  exact uniform_from_reference_rows hT hθ hwin hM (fun z => (abs_le.mp (bound z)).1) rows

end SignalDiffusion
