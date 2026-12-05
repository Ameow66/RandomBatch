module

public import SignalDiffusion.PlanarLog
public import SignalDiffusion.MollifiedPotential

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem mollify_planar (j : Mollifier 2) (χ ε : ℝ) (x : Space 2) :
    mollify j (planarNewton χ) ε x = -(χ/(2*Real.pi))*mollify j (fun z => log ‖z‖) ε x := by
  unfold mollify planarNewton
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

private theorem log_distance_ratio {ε : ℝ} (hε : 0 < ε) (x y : Space 2) :
    log (ε+‖x‖)-log (ε+‖y‖) ≤ log (1+‖x-y‖/ε) := by
  have hx : 0 < ε+‖x‖ := by positivity
  have hy : 0 < ε+‖y‖ := by positivity
  rw [← log_div hx.ne' hy.ne']
  apply log_le_log (div_pos hx hy)
  rw [div_le_iff₀ hy,add_mul,one_mul,mul_add,div_mul_cancel₀ _ hε.ne']
  linarith [norm_sub_norm_le x y,mul_nonneg (div_nonneg (norm_nonneg (x-y)) hε.le) (norm_nonneg y)]

theorem planar_signal_modulus (j : Mollifier 2) {χ : ℝ} (hχ : 0 < χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ∀ x y : Space 2,
    |mollify j (planarNewton χ) ε x-mollify j (planarNewton χ) ε y| ≤
      B+(χ/(2*Real.pi))*log (1+‖x-y‖/ε) := by
  obtain ⟨C,hC,h⟩ := planar_log_comparison j
  let k := χ/(2*Real.pi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨k*(2*C),by positivity,fun {ε} hε x y => ?_⟩
  let f := mollify j (fun z : Space 2 => log ‖z‖) ε
  have hb (z : Space 2) := abs_le.mp (h hε z).2
  have upper (z w : Space 2) : f z-f w ≤ 2*C+log (1+‖z-w‖/ε) := by
    change mollify _ _ _ z-mollify _ _ _ w ≤ _
    linarith [(hb z).2,(hb w).1,log_distance_ratio hε z w]
  have hy := upper y x
  rw [norm_sub_rev y x] at hy
  have ha : |f x-f y| ≤ 2*C+log (1+‖x-y‖/ε) := abs_le.mpr ⟨by linarith,upper x y⟩
  rw [mollify_planar,mollify_planar,← mul_sub,abs_mul,abs_neg,abs_of_nonneg hk]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left ha hk

/-- At fixed smoothing scale the ratio of two squared continuum amplitudes
grows at most quadratically in their spatial separation. -/
theorem planar_amplitude_comparison (j : Mollifier 2) {χ : ℝ} (hχ : 0 < χ)
    (hmax : χ ≤ 4*Real.pi) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {u : Space 2 → ℝ},
    (∀ y, 0 ≤ u y) → (∫ y, u y)=1 →
    (∀ x, Integrable (fun y => mollify j (planarNewton χ) ε (x-y)*u y)) →
    ∀ x y : Space 2, (amplitude (meanSignal (mollify j (planarNewton χ) ε) u x))^2 ≤
      B*(1+‖x-y‖/ε)^2*(amplitude (meanSignal (mollify j (planarNewton χ) ε) u y))^2 := by
  obtain ⟨B,hB,modulus⟩ := planar_signal_modulus j hχ
  refine ⟨exp B,exp_pos _,fun {ε} hε {u} hu hmass hi x y => ?_⟩
  let K := mollify j (planarNewton χ) ε
  let k := χ/(2*Real.pi)
  let R := 1+‖x-y‖/ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hε.le)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hk : k ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hiu : Integrable u := Integrable.of_integral_ne_zero (hmass ▸ one_ne_zero)
  have hd : meanSignal K u y-meanSignal K u x ≤ B+k*log R := by
    unfold meanSignal
    rw [← integral_sub (hi y) (hi x)]
    have h := integral_mono ((hi y).sub (hi x)) (hiu.const_mul (B+k*log R)) (fun z => by
      have hh := (abs_le.mp (modulus hε (x-z) (y-z))).1
      rw [sub_sub_sub_cancel_right] at hh
      change K (y-z)*u z-K (x-z)*u z ≤ _
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp only [K,k,R]; linarith) (hu z))
    simpa only [Pi.sub_apply,integral_const_mul,hmass,mul_one] using h
  have ex := exp_le_exp.mpr (show -(meanSignal K u x) ≤ B+2*log R+(-(meanSignal K u y)) by
    linarith [mul_le_mul_of_nonneg_right hk (log_nonneg hR)])
  rw [exp_add,exp_add,mul_comm 2 (log R),← rpow_def_of_pos hR',rpow_two] at ex
  have hone : 1 ≤ exp B*R^2 := one_le_mul_of_one_le_of_one_le (one_le_exp hB) (one_le_pow₀ hR)
  change (amplitude (meanSignal K u x))^2 ≤ exp B*R^2*(amplitude (meanSignal K u y))^2
  unfold amplitude
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith only [ex,hone]

/-- The deterministic coefficient at the origin has integrable square in
time. It suffices to use one bounded reference path with finite quadratic
variation. No reference moment away from time zero is assumed here. -/
theorem Coupling.planar_clock_integrable {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ : Space 2 → ℝ} (j : Mollifier 2)
    {ε χ τ T : ℝ} (hε : 0 < ε) (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi)
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (i : Fin N) :
    IntegrableOn (fun t => (amplitude (meanSignal (mollify j (planarNewton χ) ε) (sys.density t) 0))^2) (Ioc 0 T) := by
  let K := mollify j (planarNewton χ) ε
  have hmK : Measurable K := measurable_mollify j (by unfold planarNewton; fun_prop) ε
  have hm : Measurable (fun t => meanSignal K (sys.density t) 0) := by
    have hp : Measurable (fun z : ℝ × Space 2 => K (0-z.2)*sys.density z.1 z.2) :=
      (hmK.comp (measurable_const.sub measurable_snd)).mul sys.density_measurable
    exact hp.stronglyMeasurable.integral_prod_right'.measurable
  have hme : Measurable (fun t => (amplitude (meanSignal K (sys.density t) 0))^2) := by
    unfold amplitude; fun_prop
  obtain ⟨ω,hw,hint⟩ := (sys.continuous_paths.and (sys.reference_eq i).square_integrable).exists
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t => sys.reference t ω i) (hw i).2
  obtain ⟨B,hB,h⟩ := planar_amplitude_comparison j hχ hmax
  apply (hint.const_mul (B*(1+max 0 R/ε)^2)).mono' hme.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have he := h hε (sys.density_nonneg t ht') (sys.density_mass t ht') (sys.mean_integrable t ht') 0 (sys.reference t ω i)
  rw [zero_sub,norm_neg] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hB.le
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (div_le_div_of_nonneg_right ((hR t ht').trans (le_max_right ..)) hε.le) _) 2

end SignalDiffusion
