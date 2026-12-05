module

public import SignalDiffusion.Kernels
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace SignalDiffusion
open Real
open RBMProof (Space)

theorem planar_newton_slope {χ : ℝ} (hχ : 0 ≤ χ) {x : Space 2} (hx : x ≠ 0) :
    ‖fderiv ℝ (planarNewton χ) x‖ ≤ (χ/(2*Real.pi))/‖x‖ := by
  have hr := norm_pos_iff.mpr hx
  have hn := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have h := (hn.hasFDerivAt.log hr.ne').const_mul (-(χ/(2*Real.pi)))
  rw [show fderiv ℝ (planarNewton χ) x = _ from h.fderiv,norm_smul,norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ χ/(2*Real.pi)),
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  have hb : ‖fderiv ℝ (norm : Space 2 → ℝ) x‖ ≤ 1 :=
    NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := Space 2))
  rw [div_eq_mul_inv (χ/(2*Real.pi))]
  gcongr
  exact mul_le_of_le_one_right (by positivity) hb

theorem bracket_le {s r : ℝ} (hs : s ≤ 1) (hr : 0 ≤ r) :
    (sqrt (1+r^2))^s ≤ 1+r := by
  have ha : 1 ≤ sqrt (1+r^2) := (Real.one_le_sqrt).mpr (by nlinarith [sq_nonneg r])
  have hb := rpow_le_rpow_of_exponent_le ha hs
  rw [rpow_one] at hb
  apply hb.trans
  apply (sqrt_le_left (by linarith)).mpr
  nlinarith

/-- In the far part of the planar weighted-slope integral the derivative
weight grows no faster than the separation. This is the use of χ ≤ 4π. -/
theorem planar_far_weight {χ ε : ℝ} (hχ : χ ≤ 4*Real.pi) {x y : Space 2}
    (hx : 2 ≤ ‖x‖) (hy : ‖y‖ ≤ ‖x‖/2) :
    ((sqrt (1+‖x‖^2))^(χ/(4*Real.pi)) + (sqrt (1+‖y‖^2))^(χ/(4*Real.pi))) /
      max ‖x-y‖ ε ≤ 5 := by
  have hs : χ/(4*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hχ
  have hdist := norm_sub_norm_le x y
  have hm := le_max_left ‖x-y‖ ε
  have hp : 0 < max ‖x-y‖ ε := by linarith
  apply (div_le_iff₀ hp).mpr
  linarith [bracket_le hs (norm_nonneg x),bracket_le hs (norm_nonneg y)]

end SignalDiffusion
