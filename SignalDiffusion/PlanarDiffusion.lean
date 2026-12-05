module

public import SignalDiffusion.PlanarClock

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem planar_log_upper (j : Mollifier 2) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (x : Space 2) :
    mollify j (fun z => log ‖z‖) ε x ≤ log (1+‖x‖) := by
  obtain ⟨_,_,h⟩ := planar_log_comparison j
  have hmaj := j.integrable_weight.mul_const (log (1+‖x‖))
  apply (integral_mono (h hε x).1 hmaj _).trans_eq
  · rw [integral_mul_const,j.mass,one_mul]
  · intro z
    by_cases hz : ‖z‖ ≤ 1
    · apply mul_le_mul_of_nonneg_left _ (j.nonneg _)
      by_cases he : x-ε • z = 0
      · simpa only [he,norm_zero,log_zero] using log_nonneg (le_add_of_nonneg_right (a := 1) (norm_nonneg x))
      have hsm : ‖ε • z‖ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]; exact (mul_le_of_le_one_right hε.le hz).trans hε₁
      exact log_le_log (norm_pos_iff.mpr he) (by linarith [norm_sub_le x (ε • z)])
    · simp [j.outside_ball _ (lt_of_not_ge hz)]

/-- Jensen's estimate for the actual mollified signal. The tangent line of
log at 3(1+|x|²+m₂) allows direct integration against the density. The
constant is independent of the mollifier, the smoothing length and the law. -/
theorem planar_diffusion_second_moment (j : Mollifier 2) {ε χ : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) {u : Space 2 → ℝ}
    (hu : ∀ y, 0 ≤ u y) (hmass : (∫ y, u y)=1)
    (hmom : Integrable (fun y => ‖y‖^2*u y)) (x : Space 2)
    (hi : Integrable (fun y => mollify j (planarNewton χ) ε (x-y)*u y)) :
    (amplitude (meanSignal (mollify j (planarNewton χ) ε) u x))^2 ≤
      2+6*(1+‖x‖^2+∫ y, ‖y‖^2*u y) := by
  let k := χ/(2*Real.pi)
  let m := ∫ y, ‖y‖^2*u y
  let M := 3*(1+‖x‖^2+m)
  let K := mollify j (planarNewton χ) ε
  have hm : 0 ≤ m := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hu y)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' : k ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have dom (y : Space 2) : -(K (x-y)) ≤ (log M - 1) + (3/M)*(1+‖x‖^2+‖y‖^2) := by
    let b := 1+‖x-y‖
    have hb : 0 < b := by dsimp [b]; positivity
    have hb₁ : 1 ≤ b := le_add_of_nonneg_right (norm_nonneg _)
    have hlog : -K (x-y) ≤ 2*log b := by
      change -(mollify _ (planarNewton χ) _ _) ≤ _
      rw [mollify_planar,neg_mul,neg_neg]
      exact (mul_le_mul_of_nonneg_left (planar_log_upper j hε hε₁ _) hk).trans
        (mul_le_mul_of_nonneg_right hk' (log_nonneg hb₁))
    have hs : b^2 ≤ 3*(1+‖x‖^2+‖y‖^2) := by
      have hsq := pow_le_pow_left₀ hb.le (add_le_add_right (norm_sub_le x y) 1) 2
      nlinarith only [hsq,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-1),sq_nonneg (‖y‖-1)]
    have hx := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hb) hM)
    rw [log_div (sq_pos_of_pos hb).ne' hM.ne',log_pow] at hx
    have hdiv := div_le_div_of_nonneg_right hs hM.le
    rw [mul_div_right_comm] at hdiv
    push_cast at hx
    linarith
  have hiu : Integrable u := Integrable.of_integral_ne_zero (hmass ▸ one_ne_zero)
  let c := (log M-1)+(3/M)*(1+‖x‖^2)
  have hmaj : Integrable (fun y => c*u y + (3/M)*(‖y‖^2*u y)) :=
    (hiu.const_mul c).add (hmom.const_mul _)
  have he : -(meanSignal K u x) ≤ log M := by
    rw [meanSignal,← integral_neg]
    apply (integral_mono hi.neg hmaj _).trans_eq
    · rw [integral_add (hiu.const_mul c) (hmom.const_mul _),integral_const_mul,integral_const_mul,hmass,mul_one]
      change c+(3/M)*m = log M
      dsimp only [c]
      field_simp
      dsimp only [M]; ring
    · intro y
      have h := mul_le_mul_of_nonneg_right (dom y) (hu y)
      change -(K (x-y)*u y) ≤ c*u y+(3/M)*(‖y‖^2*u y)
      dsimp only [c]; linarith only [h]
  have he' := exp_le_exp.mpr he
  rw [exp_log hM] at he'
  change (amplitude (meanSignal K u x))^2 ≤ _
  rw [amplitude,sq_sqrt (by positivity)]
  dsimp only [M,m] at he'; linarith

end SignalDiffusion
