module

public import SignalDiffusion.PlanarClock

@[expose] public section
noncomputable section
open Real MeasureTheory Set Metric
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem unit_log_local_lipschitz (j : Mollifier 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x h : Space 2, ‖x‖ ≤ 8 → ‖h‖ ≤ 2 →
    |mollify j (fun z => log ‖z‖) 1 (x+h)-mollify j (fun z => log ‖z‖) 1 x| ≤ B*‖h‖ := by
  obtain ⟨L,hL,hj,hlip⟩ := mollifier_weight_bounds j
  obtain ⟨H,hH,hpow⟩ := translated_power_ball (d := 2) (by decide) (a := 1) (by norm_num) (by norm_num) 4
  let U := ball (0 : Space 2) 4
  let D := volume.real U*12+H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨L*D,mul_nonneg hL.le hD,fun x h hx hh => ?_⟩
  let f (z : Space 2) := log ‖x-z‖
  have hone : IntegrableOn (fun _ : Space 2 => (12:ℝ)) U := integrableOn_const (measure_ball_lt_top ..).ne
  obtain ⟨hpInt,hval⟩ := hpow x
  have hdom : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ 12+‖x-z‖^(-(1:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball,ae_restrict_of_ae (volume.ae_ne x)] with z hz hne
    have hr : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hrad : ‖z‖ < 4 := by simpa [U] using hz
    have h₁ := log_le_sub_one_of_pos hr
    have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [log_inv] at h₂
    rw [Real.norm_eq_abs,abs_le,rpow_neg_one]
    dsimp only [f]; constructor <;> linarith [norm_sub_le x z,(inv_pos.mpr hr).le]
  have hmf : Measurable f := by dsimp [f]; fun_prop
  have hf : IntegrableOn f U := (hone.add hpInt).mono' hmf.aestronglyMeasurable.restrict hdom
  have hmass : (∫ z in U, ‖f z‖) ≤ D := by
    apply (integral_mono_ae hf.norm (hone.add hpInt) hdom).trans
    simp only [Pi.add_apply]; rw [integral_add hone hpInt,setIntegral_const,smul_eq_mul]
    exact add_le_add_right hval _
  have restr (v : Space 2) (hv : ‖v‖ ≤ 2) : (∫ z, j.weight (z+v)*f z) = ∫ z in U, j.weight (z+v)*f z := by
    symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hrad : 4 ≤ ‖z‖ := by simpa [U] using hz
    have ht : ‖z‖ ≤ ‖z+v‖+‖v‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (z+v) v
    simp [j.outside_ball _ (by linarith : 1 < ‖z+v‖)]
  have hi (v : Space 2) : IntegrableOn (fun z => j.weight (z+v)*f z) U := by
    apply (hf.norm.const_mul L).mono' ((j.smooth.continuous.measurable.comp (measurable_id.add_const v)).mul (by dsimp [f]; fun_prop)).aestronglyMeasurable.restrict
    exact ae_of_all _ fun z => by
      change ‖j.weight (z+v)*f z‖ ≤ _
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (hj (z+v)) (abs_nonneg (f z))
  have h₀ : mollify j (fun z => log ‖z‖) 1 x = ∫ z in U, j.weight z*f z := by simpa only [f,mollify,one_smul,add_zero] using restr 0 (by simp)
  have h₁ : mollify j (fun z => log ‖z‖) 1 (x+h) = ∫ z in U, j.weight (z+h)*f z := by
    rw [← restr h hh]; simpa only [mollify,one_smul,f,add_sub_add_right_eq_sub] using
      (integral_add_right_eq_self (μ := volume) (fun z : Space 2 => j.weight z*log ‖x+h-z‖) h).symm
  have hi₀ : IntegrableOn (fun z => j.weight z*f z) U := by simpa using hi 0
  rw [h₁,h₀,← integral_sub (hi h) hi₀,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (f := fun z => j.weight (z+h)*f z-j.weight z*f z) (hf.norm.const_mul (L*‖h‖))
    (ae_of_all (volume.restrict U) fun z => by
      simpa only [← sub_mul,Real.norm_eq_abs,abs_mul,add_sub_cancel_left] using
        mul_le_mul_of_nonneg_right (hlip (z+h) z) (abs_nonneg (f z)))).trans
  rw [integral_const_mul,mul_right_comm L D]
  exact mul_le_mul_of_nonneg_left hmass (mul_nonneg hL.le (norm_nonneg _))

theorem scaled_log_identity (j : Mollifier 2) {ε : ℝ} (hε : 0 < ε) (x : Space 2) :
    mollify j (fun z => log ‖z‖) ε x = log ε + mollify j (fun z => log ‖z‖) 1 (ε⁻¹ • x) := by
  let y := ε⁻¹ • x
  obtain ⟨_,_,unit⟩ := unit_log_comparison j
  have he : (fun z => j.weight z*log ‖x-ε • z‖) =ᵐ[volume]
      (fun z => j.weight z*log ε+j.weight z*log ‖y-z‖) := by
    filter_upwards [volume.ae_ne y] with z hz
    rw [show x-ε • z = ε • (y-z) by simp [y,smul_sub,smul_smul,hε.ne'],norm_smul,Real.norm_eq_abs,
      abs_of_pos hε,log_mul hε.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)),mul_add]
  simp only [mollify,one_smul,integral_congr_ae he,integral_add (j.integrable_weight.mul_const _) (unit y).1,
    integral_mul_const,j.mass,one_mul,y]

/-- Local increments of the planar mollified logarithm retain inverse
distance decay at infinity. A uniform Lipschitz constant of order 1/ε
would lose that decay and invalidate the weighted row estimate. -/
theorem planar_mollified_slope (j : Mollifier 2) {χ : ℝ} (hχ : 0 < χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ∀ x h : Space 2, ‖h‖ ≤ 2*ε →
    |mollify j (planarNewton χ) ε (x+h)-mollify j (planarNewton χ) ε x| ≤
      B / max ‖x‖ ε * ‖h‖ := by
  obtain ⟨D,hD,localLip⟩ := unit_log_local_lipschitz j
  obtain ⟨_,_,hlog⟩ := planar_log_comparison j
  let k := χ/(2*Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  let C := 2+8*D
  have hC : 2 ≤ C := by dsimp [C]; linarith
  refine ⟨k*C,mul_pos hk (by linarith),fun {ε} hε x h hh => ?_⟩
  rw [mollify_planar,mollify_planar,← mul_sub,abs_mul,abs_neg,abs_of_pos hk]
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  by_cases hx : ‖x‖ ≤ 8*ε
  · rw [scaled_log_identity j hε,scaled_log_identity j hε,add_sub_add_left_eq_sub,smul_add]
    have hn (z : Space 2) : ‖ε⁻¹ • z‖ = ‖z‖/ε := by simp [norm_smul,abs_of_pos hε,div_eq_inv_mul]
    have hu := localLip (ε⁻¹ • x) (ε⁻¹ • h) (by rw [hn]; exact (div_le_iff₀ hε).mpr hx)
      (by rw [hn]; exact (div_le_iff₀ hε).mpr hh)
    rw [hn] at hu
    apply hu.trans
    rw [← mul_div_assoc, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
    apply (div_le_div_iff₀ hε (hε.trans_le (le_max_right ..))).mpr
    have hmax : max ‖x‖ ε ≤ 8*ε := max_le hx (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hmax hD,hC,hε.le,show C = 2+8*D from rfl]
  · have hx' := lt_of_not_ge hx
    have hr : 0 < ‖x‖ := by linarith
    rw [max_eq_left (by linarith : ε ≤ ‖x‖),mollify,mollify,← integral_sub (hlog hε (x+h)).1 (hlog hε x).1]
    let b := C/‖x‖*‖h‖
    have hbound (w : Space 2) (hw : ‖w‖ ≤ 1) : |log ‖x+h-ε • w‖ - log ‖x-ε • w‖| ≤ b := by
      have hsm : ‖ε • w‖ ≤ ε := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]; exact mul_le_of_le_one_right hε.le hw
      let u := ‖x+h-ε • w‖
      let v := ‖x-ε • w‖
      have hv : ‖x‖/2 ≤ v := by dsimp [v]; linarith [norm_sub_norm_le x (ε • w)]
      have hu : ‖x‖/2 ≤ u := by dsimp [u]; linarith [norm_sub_norm_le (x+h) (ε • w),show ‖x‖ ≤ ‖x+h‖+‖h‖ by simpa using norm_sub_le (x+h) h]
      have hdiff : |u-v| ≤ ‖h‖ := by simpa [u,v] using abs_norm_sub_norm_le (x+h-ε • w) (x-ε • w)
      have one {u v : ℝ} (hu : ‖x‖/2 ≤ u) (hv : ‖x‖/2 ≤ v) (hd : u-v ≤ ‖h‖) : log u-log v ≤ b := by
        have hu' := (half_pos hr).trans_le hu
        have hv' := (half_pos hr).trans_le hv
        have he := log_le_sub_one_of_pos (div_pos hu' hv')
        rw [log_div hu'.ne' hv'.ne'] at he
        apply he.trans
        rw [show u/v-1=(u-v)/v by rw [sub_div,div_self hv'.ne']]
        apply (div_le_div_of_nonneg_right hd hv'.le).trans
        have hh₁ := div_le_div_of_nonneg_left (norm_nonneg h) (half_pos hr) hv
        dsimp only [b]; apply hh₁.trans
        calc ‖h‖/(‖x‖/2) = (2/‖x‖)*‖h‖ := by field_simp
             _ ≤ C/‖x‖*‖h‖ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hr.le) (norm_nonneg h)
      exact abs_le.mpr ⟨by linarith [one hv hu (by linarith [(abs_le.mp hdiff).1])],one hu hv (abs_le.mp hdiff).2⟩
    have hmaj := j.integrable_weight.mul_const b
    apply (norm_integral_le_of_norm_le (f := fun w => j.weight w*log ‖x+h-ε • w‖-j.weight w*log ‖x-ε • w‖) hmaj (ae_of_all _ fun w => ?_)).trans_eq
    · rw [integral_mul_const,j.mass,one_mul]
    · by_cases hw : ‖w‖ ≤ 1
      · simpa only [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (j.nonneg _)] using mul_le_mul_of_nonneg_left (hbound w hw) (j.nonneg w)
      · simp [j.outside_ball _ (lt_of_not_ge hw)]

end SignalDiffusion
