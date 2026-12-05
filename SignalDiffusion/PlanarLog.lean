module

public import SignalDiffusion.NearPotential
public import SignalDiffusion.PlanarWeightedMean

@[expose] public section
noncomputable section
open Real MeasureTheory Set Metric
namespace SignalDiffusion
open RBMProof (Space Mollifier)

/-- The unit-scale smoothed logarithm differs from log(1+|x|) by a bounded
amount, including at the origin. No symmetry of the mollifier is required. -/
theorem unit_log_comparison (j : Mollifier 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space 2,
      Integrable (fun z => j.weight z*log ‖x-z‖) ∧
      |(∫ z, j.weight z*log ‖x-z‖) - log (1+‖x‖)| ≤ C := by
  obtain ⟨L,hL,hj,-⟩ := mollifier_weight_bounds j
  obtain ⟨B,hB,hpow⟩ := translated_power_ball (d := 2) (by decide) (a := 1) (by norm_num) (by norm_num) 2
  let U := ball (0 : Space 2) 2
  let C := 4 + L*B
  have hC : 4 ≤ C := le_add_of_nonneg_right (mul_nonneg hL.le hB)
  refine ⟨C,by linarith,fun x => ?_⟩
  let R := 1+‖x‖
  have hR : 0 < R := by dsimp [R]; positivity
  let g (z : Space 2) := j.weight z*(log ‖x-z‖-log R)
  let b (z : Space 2) := (U.indicator (fun z => ‖x-z‖^(-(1:ℝ)))) z
  have hib : Integrable b := (integrable_indicator_iff measurableSet_ball).mpr (hpow x).1
  have hb (z : Space 2) : 0 ≤ b z := indicator_nonneg (fun z _ => rpow_nonneg (norm_nonneg _) _) z
  have hmaj : Integrable (fun z => j.weight z*4+L*b z) := (j.integrable_weight.mul_const 4).add (hib.const_mul L)
  have hme : Measurable g := by dsimp [g]; exact j.smooth.continuous.measurable.mul (by fun_prop)
  have dom : ∀ᵐ z ∂volume, ‖g z‖ ≤ j.weight z*4+L*b z := by
    filter_upwards [volume.ae_ne x] with z hz
    by_cases hw : ‖z‖ ≤ 1
    · have hU : z ∈ U := by simpa [U] using (show ‖z‖ < 2 by linarith)
      have hdist : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
      have hdist' : ‖x-z‖ ≤ R := by dsimp [R]; linarith [norm_sub_le x z]
      have hdiff : log ‖x-z‖ ≤ log R := log_le_log hdist hdist'
      simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg (j.nonneg z),abs_of_nonpos (sub_nonpos.mpr hdiff),
        b,indicator_of_mem hU,rpow_neg_one]
      by_cases hx : ‖x‖ ≤ 2
      · have hb' : log R ≤ 4 := by dsimp [R] at *; linarith [log_le_sub_one_of_pos hR]
        have hlow := log_le_sub_one_of_pos (inv_pos.mpr hdist)
        rw [log_inv] at hlow
        have hweight : j.weight z ≤ L := (le_abs_self _).trans (hj z)
        nlinarith only [mul_le_mul_of_nonneg_left (show -(log ‖x-z‖-log R) ≤ 4+‖x-z‖⁻¹ by linarith) (j.nonneg z),
          mul_le_mul_of_nonneg_right hweight (inv_nonneg.mpr hdist.le)]
      · have hh : R ≤ 3*‖x-z‖ := by dsimp [R]; linarith [norm_sub_norm_le x z]
        have hl := log_le_log hR hh
        rw [log_mul (by norm_num) hdist.ne'] at hl
        have h3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
        exact (mul_le_mul_of_nonneg_left (by linarith) (j.nonneg z)).trans
          (le_add_of_nonneg_right (mul_nonneg hL.le (inv_nonneg.mpr hdist.le)))
    · simpa only [g,j.outside_ball _ (lt_of_not_ge hw),zero_mul,norm_zero,zero_add] using mul_nonneg hL.le (hb z)
  have hi := hmaj.mono' hme.aestronglyMeasurable dom
  have hconst := j.integrable_weight.mul_const (log R)
  have he (z : Space 2) : g z+j.weight z*log R = j.weight z*log ‖x-z‖ := by dsimp [g]; ring
  have hraw : Integrable (fun z => j.weight z*log ‖x-z‖) := (hi.add hconst).congr (ae_of_all _ he)
  refine ⟨hraw,?_⟩
  change |(∫ z, j.weight z*log ‖x-z‖)-log R| ≤ C
  have hdiff : (∫ z, g z) = (∫ z, j.weight z*log ‖x-z‖)-log R := by
    simp only [g,mul_sub]; rw [integral_sub hraw hconst,integral_mul_const,j.mass,one_mul]
  rw [← hdiff,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hmaj dom).trans
  rw [integral_add (j.integrable_weight.mul_const 4) (hib.const_mul L),integral_mul_const,j.mass,one_mul,integral_const_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hL.le
  change (∫ z, U.indicator (fun z => ‖x-z‖^(-(1:ℝ))) z) ≤ B
  rw [integral_indicator (show MeasurableSet U from measurableSet_ball)]
  exact (hpow x).2

/-- Scaling the convolution cancels its additive log ε. The comparison
constant remains uniform down to arbitrarily small positive scales. -/
theorem planar_log_comparison (j : Mollifier 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ x : Space 2,
      Integrable (fun z => j.weight z*log ‖x-ε • z‖) ∧
      |mollify j (fun z => log ‖z‖) ε x - log (ε+‖x‖)| ≤ C := by
  obtain ⟨C,hC,h⟩ := unit_log_comparison j
  refine ⟨C,hC,fun {ε} hε x => ?_⟩
  let y := ε⁻¹ • x
  have hn : ‖y‖ = ε⁻¹*‖x‖ := by simp [y,norm_smul,abs_of_pos hε]
  have hid (z : Space 2) : x-ε • z = ε • (y-z) := by simp [y,smul_sub,smul_smul,hε.ne']
  have he : (fun z => j.weight z*log ‖x-ε • z‖) =ᵐ[volume]
      (fun z => j.weight z*log ε+j.weight z*log ‖y-z‖) := by
    filter_upwards [volume.ae_ne y] with z hz
    rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos hε,log_mul hε.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)),mul_add]
  have hi := j.integrable_weight.mul_const (log ε)
  obtain ⟨hi',hb⟩ := h y
  refine ⟨(hi.add hi').congr he.symm,?_⟩
  have hs : ε+‖x‖ = ε*(1+‖y‖) := by rw [hn,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]
  rw [mollify,integral_congr_ae he,integral_add hi hi',integral_mul_const,j.mass,one_mul,hs,
    log_mul hε.ne' (by positivity),add_sub_add_left_eq_sub]
  exact hb

end SignalDiffusion
