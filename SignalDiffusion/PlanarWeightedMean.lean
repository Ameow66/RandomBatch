module

public import SignalDiffusion.Planar
public import SignalDiffusion.PowerEnvelope

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace SignalDiffusion
open RBMProof (Space BoundedDensity densityLaw)

/-- In the plane the tag weight can be transferred to the partner at the
cost of a single separation. Young's inequality then only needs the third
moment of the partner and the locally integrable inverse power 3/2. -/
theorem planar_weight_domination {s ε : ℝ} (hs : s ≤ 1) (hε : 0 < ε)
    {x y : Space 2} (hxy : x ≠ y) :
    ((sqrt (1+‖x‖^2))^s + (sqrt (1+‖y‖^2))^s) / max ‖x-y‖ ε ≤
      1 + 2*((1+‖y‖)^3 + ‖x-y‖^(-(3/2:ℝ))) := by
  let r := ‖x-y‖
  let w := 1+‖y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hpow : r^(-(1/2:ℝ)) * r⁻¹ = r^(-(3/2:ℝ)) := by
    rw [← rpow_neg_one,← rpow_add hr]; norm_num
  have hsq : (r^(-(1/2:ℝ)))^2 = r⁻¹ := by
    rw [← rpow_natCast,← rpow_mul hr.le]; norm_num; exact rpow_neg_one _
  have hprod : w*r⁻¹ ≤ w^3+r^(-(3/2:ℝ)) := by
    by_cases h : w ≤ r^(-(1/2:ℝ))
    · exact ((mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)).trans_eq hpow).trans
        (le_add_of_nonneg_left (pow_nonneg hw _))
    · have h' := pow_le_pow_left₀ (rpow_pos_of_pos hr _).le (le_of_not_ge h) 2
      rw [hsq] at h'
      nlinarith only [mul_le_mul_of_nonneg_left h' hw,(rpow_pos_of_pos hr (-(3/2:ℝ))).le]
  have hnum : (sqrt (1+‖x‖^2))^s + (sqrt (1+‖y‖^2))^s ≤ r+2*w := by
    dsimp only [r,w]; linarith [bracket_le hs (norm_nonneg x),bracket_le hs (norm_nonneg y),norm_sub_norm_le x y]
  calc
    _ ≤ (r+2*w) / max r ε := div_le_div_of_nonneg_right hnum (hε.trans_le (le_max_right ..)).le
    _ ≤ (r+2*w)/r := div_le_div_of_nonneg_left (by positivity) hr (le_max_left ..)
    _ = 1+2*(w*r⁻¹) := by field_simp
    _ ≤ _ := by linarith

/-- The mean weighted slope in the PDF, uniform also in the tagged position
and mollification radius. The moment input belongs to the one-time law. -/
theorem planar_weighted_mean {D : ℝ} (hD : 0 ≤ D) (M : ℝ) :
    ∃ B : ℝ, ∀ {u : Space 2 → ℝ}, BoundedDensity u D →
    Integrable (fun y => u y*(1+‖y‖)^3) → (∫ y, u y*(1+‖y‖)^3) ≤ M →
    ∀ {s ε : ℝ}, s ≤ 1 → 0 < ε → ∀ x : Space 2,
      (∫ y, ((sqrt (1+‖x‖^2))^s+(sqrt (1+‖y‖^2))^s)/max ‖x-y‖ ε ∂densityLaw u) ≤ B := by
  obtain ⟨B,hB,hpow⟩ := RBMProof.boundedDensity_power (n := 1) (a := 3/2) (by norm_num) (by norm_num) hD
  refine ⟨1+2*(M+B),fun {u} hu hmi hm {s ε} hs hε x => ?_⟩
  obtain ⟨hi,he⟩ := hpow hu x
  rw [densityLaw_integral hu]
  let f (y : Space 2) := u y*(1+‖y‖)^3
  let g (y : Space 2) := u y*‖x-y‖^(-(3/2:ℝ))
  have hmaj : Integrable (fun y => u y + 2*(f y+g y)) := hu.integrable.add ((hmi.add hi).const_mul 2)
  apply (integral_mono_of_nonneg _ hmaj _).trans
  · have hfg : Integrable (fun y => f y+g y) := hmi.add hi
    rw [integral_add hu.integrable (hfg.const_mul 2),integral_const_mul]
    rw [integral_add (μ := volume) (f := f) (g := g) hmi hi,hu.mass]
    dsimp only [f,g]
    linarith
  · exact ae_of_all _ fun y => mul_nonneg (hu.nonneg _) (div_nonneg (add_nonneg
      (rpow_nonneg (sqrt_nonneg _) _) (rpow_nonneg (sqrt_nonneg _) _)) (hε.trans_le (le_max_right ..)).le)
  · filter_upwards [volume.ae_ne x] with y hy
    have h := mul_le_mul_of_nonneg_left (planar_weight_domination hs hε hy.symm) (hu.nonneg y)
    dsimp only [f,g]; linarith only [h]

end SignalDiffusion
