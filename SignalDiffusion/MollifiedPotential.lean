module

public import SignalDiffusion.NearPotential

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem measurable_mollify {d : ℕ} (j : Mollifier d) {K : Space d → ℝ} (hm : Measurable K)
    (ε : ℝ) : Measurable (mollify j K ε) := by
  have h : Measurable (fun z : Space d × Space d => j.weight z.2*K (z.1-ε • z.2)) :=
    (j.smooth.continuous.measurable.comp measurable_snd).mul (hm.comp (measurable_fst.sub (measurable_snd.const_smul ε)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem compare_inverse_power {r u b : ℝ} (hr : 0 < r) (hu : 0 < u) (hb : 0 ≤ b)
    (hle : r ≤ 8*u) : u^(-b) ≤ (8:ℝ)^b*r^(-b) := by
  have he := rpow_le_rpow_of_nonpos hr hle (neg_nonpos.mpr hb)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) hu.le] at he
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (8:ℝ)^b by positivity)
  rwa [← mul_assoc,← rpow_add (by norm_num : (0:ℝ) < 8),add_neg_cancel,rpow_zero,one_mul] at h

private theorem weighted_sample {d : ℕ} (j : Mollifier d) (f : Space d → ℝ) (hm : Measurable f)
    {V : ℝ} (h : ∀ w, ‖w‖ ≤ 1 → |f w| ≤ V) :
    Integrable (fun w => j.weight w*f w) ∧ |∫ w, j.weight w*f w| ≤ V := by
  have dom (w : Space d) : ‖j.weight w*f w‖ ≤ j.weight w*V := by
    by_cases hw : ‖w‖ ≤ 1
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (j.nonneg w)]
      exact mul_le_mul_of_nonneg_left (h w hw) (j.nonneg w)
    · simp [j.outside_ball _ (lt_of_not_ge hw)]
  have hi := j.integrable_weight.mul_const V
  exact ⟨hi.mono' (j.smooth.continuous.measurable.mul hm).aestronglyMeasurable (ae_of_all _ dom),
    (norm_integral_le_of_norm_le hi (ae_of_all _ dom)).trans_eq (by rw [integral_mul_const,j.mass,one_mul])⟩

/-- Pointwise bounds for the mollified potential and its local increments.
Both use the capped distance, so averaging their absolute values requires
only the regularity of the independent reference density. -/
theorem mollified_power_envelopes {d : ℕ} (hd : 1 ≤ d) {a C : ℝ} (ha : 0 ≤ a) (had : a < d)
    (hC : 0 < C) (j : Mollifier d) {K : Space d → ℝ} (hm : Measurable K)
    (diff : ∀ z ≠ 0, DifferentiableAt ℝ K z)
    (size : ∀ z ≠ 0, |K z| ≤ C*(1+‖z‖^(-a)))
    (deriv : ∀ z ≠ 0, ‖fderiv ℝ K z‖ ≤ C*(1+‖z‖^(-(a+1)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x h : Space d, ‖h‖ ≤ 2*ε →
      |mollify j K ε x| ≤ B*(1+cappedInverse ε a x) ∧
      |mollify j K ε (x+h)-mollify j K ε x| ≤ (B*(1+cappedInverse ε (a+1) x))*‖h‖ := by
  obtain ⟨G,hG,hnear⟩ := mollified_global_bounds hd ha had hC j hm size
  let D := max G C
  let B := D*(8:ℝ)^(a+1)
  have hDG : G ≤ D := le_max_left .. 
  have hDC : C ≤ D := le_max_right ..
  have hD : 0 < D := hC.trans_le hDC
  have hb₁ : 0 ≤ a+1 := by linarith
  have hB : 0 < B := mul_pos hD (rpow_pos_of_pos (by norm_num) _)
  have hBD : D ≤ B := le_mul_of_one_le_right hD.le (one_le_rpow (by norm_num) hb₁)
  refine ⟨B,hB,fun {ε} hε hε₁ x h hh => ?_⟩
  let r := max ε ‖x‖
  have hr : 0 < r := hε.trans_le (le_max_left ..)
  have compare {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b) (hba : b ≤ a+1) (hle : r ≤ 8*u) :
      D*(1+u^(-b)) ≤ B*(1+cappedInverse ε b x) := by
    have hcmp := compare_inverse_power hr hu hb hle
    have hbig := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hba
    have hp := mul_le_mul_of_nonneg_left
      (hcmp.trans (mul_le_mul_of_nonneg_right hbig (rpow_pos_of_pos hr _).le)) hD.le
    change D*(1+u^(-b)) ≤ B*(1+r^(-b))
    dsimp only [B] at *
    linarith only [hp,hBD]
  by_cases hx : ‖x‖ ≤ 8*ε
  · have hle : r ≤ 8*ε := max_le (by linarith) hx
    obtain ⟨hs,hi⟩ := hnear hε hε₁ x h hh
    have sub (b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a+1) :
        G*ε^(-b) ≤ B*(1+cappedInverse ε b x) :=
      (mul_le_mul hDG (le_add_of_nonneg_left zero_le_one) (rpow_pos_of_pos hε _).le hD.le).trans (compare hε hb hba hle)
    exact ⟨hs.trans (sub a ha (by linarith)),hi.trans (mul_le_mul_of_nonneg_right (sub _ hb₁ le_rfl) (norm_nonneg _))⟩
  · have hx' : 8*ε < ‖x‖ := lt_of_not_ge hx
    have hrx : r = ‖x‖ := max_eq_right (by linarith)
    let U := closedBall x (‖x‖/2)
    have hu {y : Space d} (hy : y ∈ U) : 0 < ‖y‖ ∧ r ≤ 8*‖y‖ := by
      have hxy : ‖x-y‖ ≤ ‖x‖/2 := by simpa [U,dist_eq_norm,norm_sub_rev y x] using hy
      rw [hrx]
      constructor <;> linarith [norm_sub_norm_le x y]
    have val {y : Space d} (hy : y ∈ U) :
        |K y| ≤ B*(1+cappedInverse ε a x) := by
      have hh' := hu hy
      exact (size y (norm_pos_iff.mp hh'.1)).trans
        ((mul_le_mul_of_nonneg_right hDC (by positivity)).trans (compare hh'.1 ha (by linarith) hh'.2))
    have inc {y z : Space d} (hy : y ∈ U) (hz : z ∈ U) :
        |K z-K y| ≤ (B*(1+cappedInverse ε (a+1) x))*‖z-y‖ := by
      apply (convex_closedBall x (‖x‖/2)).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => diff _ (norm_pos_iff.mp (hu hy).1)) _ hy hz
      intro y hy
      exact (deriv y (norm_pos_iff.mp (hu hy).1)).trans
        ((mul_le_mul_of_nonneg_right hDC (by positivity)).trans (compare (hu hy).1 hb₁ le_rfl (hu hy).2))
    have mem (w : Space d) (hw : ‖w‖ ≤ 1) : x-ε • w ∈ U ∧ x+h-ε • w ∈ U := by
      have he : ‖ε • w‖ ≤ ε := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]; exact mul_le_of_le_one_right hε.le hw
      change ‖(x-ε • w)-x‖ ≤ ‖x‖/2 ∧ ‖(x+h-ε • w)-x‖ ≤ ‖x‖/2
      rw [show (x-ε • w)-x = -(ε • w) by abel,norm_neg,show x+h-ε • w-x = h-ε • w by abel]
      constructor <;> linarith [norm_sub_le h (ε • w)]
    have hm' (z : Space d) : Measurable (fun w => K (z-ε • w)) :=
      hm.comp (measurable_const (a := z) |>.sub (measurable_id.const_smul ε))
    have hi := weighted_sample j _ (hm' x) fun w hw => val (mem w hw).1
    have hj := weighted_sample j _ (hm' (x+h)) fun w hw => val (mem w hw).2
    refine ⟨hi.2,?_⟩
    unfold mollify
    rw [← integral_sub hj.1 hi.1]
    simp only [← mul_sub]
    apply (weighted_sample j (fun w => K (x+h-ε • w)-K (x-ε • w)) ((hm' (x+h)).sub (hm' x)) ?_).2
    intro w hw
    simpa only [sub_sub_sub_cancel_right,add_sub_cancel_left] using inc (mem w hw).1 (mem w hw).2

end SignalDiffusion
