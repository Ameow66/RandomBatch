module

public import SignalDiffusion.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
namespace SignalDiffusion
open RBMProof (Space)

private theorem power_derivative_bound {d : ℕ} (a l : ℝ) (x : Space d) (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : Space d => a * ‖y‖^l) x‖ ≤ |a| * |l| * ‖x‖^(l-1) := by
  have hn := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have h := (hn.hasFDerivAt.rpow_const (p := l) (Or.inl (norm_ne_zero_iff.mpr hx))).const_mul a
  rw [h.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have hb : ‖fderiv ℝ (norm : Space d → ℝ) x‖ ≤ 1 :=
    NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ
      (x₀ := x) (lipschitzWith_one_norm (E := Space d))
  calc
    _ ≤ |a| * ((|l| * ‖x‖^(l-1))*1) := by gcongr
    _ = _ := by ring

/-- All positive scalar Newtonian potentials in dimensions three and higher
satisfy the bounded-below branch of the paper's kernel hypothesis. -/
theorem newton_envelope {d : ℕ} (hd : 3 ≤ d) {χ : ℝ} (hχ : 0 < χ) :
    NewtonianEnvelope (newton (d := d) χ) := by
  have hd' : d ≠ 2 := by omega
  have hdim : (3:ℝ) ≤ d := by exact_mod_cast hd
  let l := 2-(d:ℝ)
  let a := χ * Real.Gamma ((d:ℝ)/2-1)/(4 * Real.pi ^ ((d:ℝ)/2))
  have ha : 0 < a := by
    have hg := Real.Gamma_pos_of_pos (by linarith : 0 < (d:ℝ)/2-1)
    dsimp [a]
    positivity
  have hf : newton (d := d) χ = fun x => a * ‖x‖^l := by funext x; simp [newton, hd',a,l]
  rw [hf]
  let C := 1 + a + a*|l|
  have hC : 0 < C := by dsimp [C]; positivity
  have haC : a ≤ C := by dsimp [C]; nlinarith [mul_nonneg ha.le (abs_nonneg l)]
  have hal : a * |l| ≤ C := by dsimp [C]; linarith
  have grad (x : Space d) (hx : x ≠ 0) :
      ‖fderiv ℝ (fun y : Space d => a * ‖y‖^l) x‖ ≤ C * ‖x‖^(1-(d:ℝ)) := by
    have h := power_derivative_bound a l x hx
    rw [abs_of_pos ha, show l-1 = 1-(d:ℝ) by dsimp [l]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right hal (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨?_, C,hC,?_,?_,?_⟩
  · intro x hx
    exact (contDiffAt_const.mul ((contDiffAt_norm ℝ (n := 1) hx).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx))).contDiffWithinAt
  · intro x
    exact (neg_nonpos.mpr hC.le).trans (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx
    have hp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hx (show l ≤ 0 by dsimp [l]; linarith)
    have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hx (show 1-(d:ℝ) ≤ 0 by linarith)
    rw [abs_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hp.le _))]
    exact ⟨(mul_le_of_le_one_right ha.le h₁).trans haC,
      (grad x (norm_pos_iff.mp hp)).trans (mul_le_of_le_one_right hC.le h₂)⟩
  · intro x hx _
    rw [ite_eq_right_iff.mpr (fun h => (hd' h).elim),abs_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hx.le _))]
    exact ⟨grad x (norm_pos_iff.mp hx),mul_le_mul_of_nonneg_right haC (Real.rpow_nonneg hx.le _)⟩

theorem planar_newton_hypothesis {u₀ : Space 2 → ℝ} {χ : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4 * Real.pi) (h : AllInitialMoments u₀) :
    KernelHypothesis (planarNewton χ) u₀ := by
  right
  exact ⟨rfl,χ,hχ,hmax,by funext x; simp [planarNewton,newton],h⟩

theorem screened_nonneg {d : ℕ} {χ : ℝ} (hχ : 0 ≤ χ) (x : Space d) :
    0 ≤ screened χ x := by
  unfold screened
  split
  · exact le_rfl
  · apply mul_nonneg hχ
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    positivity

end SignalDiffusion
