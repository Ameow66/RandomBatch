module

public import SignalDiffusion.UniformSecondMoment

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier densityLaw)

theorem one_add_pow_bound (r : ℝ) (hr : 0 ≤ r) (q : ℕ) :
    (1+r)^q ≤ (2:ℝ)^q*(1+r^q) := by
  have h := pow_le_pow_left₀ (add_nonneg zero_le_one hr)
    (show 1+r ≤ 2*max 1 r by linarith [le_max_left (1:ℝ) r,le_max_right (1:ℝ) r]) q
  rw [mul_pow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 r with ha | ha
  · rw [max_eq_right ha]; linarith
  · rw [max_eq_left ha,one_pow]; linarith [pow_nonneg hr q]

/-- Transfer a coordinate moment of one reference path to a spatial moment of its law. -/
theorem Coupling.reference_weight_moment {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space 2 → ℝ} {τ T : ℝ} {response : ℝ → ℝ} (sys : Coupling 2 N p Ω P u₀ K τ T response)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℕ) {H : ℝ}
    (hinState : Integrable (fun ω => statePower (2*m+2) (sys.reference t ω i)) P)
    (hbound : (∫ ω, statePower (2*m+2) (sys.reference t ω i) ∂P) ≤ H) :
    Integrable (fun y => (1+‖y‖)^m) (densityLaw (sys.density t)) ∧
      (∫ y,(1+‖y‖)^m ∂densityLaw (sys.density t)) ≤ ((2:ℝ)^m*(2+(2:ℝ)^m))*H := by
  let q := 2*m+2
  let D := (2:ℝ)^m*(2+(2:ℝ)^m)
  let Y (r : ℝ) (ω : Ω) := sys.reference r ω i
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnorm (y : Space 2) : ‖y‖^q ≤ (2:ℝ)^m*statePower q y := by
    apply (norm_even_power_le_coordinates y m).trans
    simp only [Nat.cast_ofNat]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left zero_le_one
  have dom (y : Space 2) : (1+‖y‖)^m ≤ D*statePower q y := by
    have hpow : ‖y‖^m ≤ 1+‖y‖^q := by
      by_cases hy : 1 ≤ ‖y‖
      · exact (pow_le_pow_right₀ hy (by dsimp [q]; omega : m ≤ q)).trans (le_add_of_nonneg_left zero_le_one)
      · exact (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hy)).trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    have hsum : 1+‖y‖^m ≤ (2+(2:ℝ)^m)*statePower q y := by
      nlinarith only [hpow,statePower_one_le q y,hnorm y]
    exact (one_add_pow_bound _ (norm_nonneg _) m).trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [D]; ring))
  have law := sys.marginal i t ht
  have hme : AEStronglyMeasurable (fun y : Space 2 => (1+‖y‖)^m) (densityLaw (sys.density t)) := by fun_prop
  have hdom := hinState.const_mul D
  have hin : Integrable (fun ω => (1+‖Y t ω‖)^m) P := by
    have hYm : Measurable (Y t) := (sys.adapted_reference i).measurable
    apply hdom.mono' ((measurable_const.add hYm.norm).pow_const m).aestronglyMeasurable
    exact ae_of_all _ fun ω => by change ‖(1+‖Y t ω‖)^m‖ ≤ _; simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+‖Y t ω‖)^m)] using dom (Y t ω)
  refine ⟨?_,?_⟩
  · rw [← law.map_eq]; exact (integrable_map_measure (law.map_eq.symm ▸ hme) law.aemeasurable).mpr hin
  · rw [← law.integral_comp hme]
    apply (integral_mono hin hdom (fun ω => dom (Y t ω))).trans
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbound hD

/-- Every polynomial moment of the planar reference distribution is bounded
uniformly in smoothing scale, particle number, batch size and refresh time. -/
theorem planar_reference_moments {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ T : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hT : 0 < T) (hu : Measurable u₀)
    (hp : ∀ y, 0 ≤ u₀ y) (mass : (∫ y, u₀ y)=1) (mom : AllInitialMoments u₀) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ : ℝ}, 0 < ε → ε ≤ 1 → ∀ {N p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (_i : Fin N) (t : ℝ),
    t ∈ Icc 0 T → Integrable (fun y => (1+‖y‖)^m) (densityLaw (sys.density t)) ∧
      (∫ y, (1+‖y‖)^m ∂densityLaw (sys.density t)) ≤ B := by
  obtain ⟨B,hB,second⟩ := planar_uniform_second j hχ hmax hT (statePower_of_moments hu hp mass mom 2)
  let q := 2*m+2
  let A := 8+6*B
  let G := A^(m+1)*(2:ℝ)^(m+1)*(1+(2:ℝ)^m)
  let D := (2:ℝ)^m*(2+(2:ℝ)^m)
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let M := ∫ y, statePower q y ∂densityLaw u₀
  have hM : 0 ≤ M := integral_nonneg fun y => zero_le_one.trans (statePower_one_le _ y)
  let H := M*exp (gaussianMomentConstant (2*m)*(T+2*meshStateFactor 2 q*(T*G)))
  have hH : 0 ≤ H := mul_nonneg hM (exp_pos _).le
  refine ⟨D*H,mul_nonneg hD hH,fun {ε τ} hε hε₁ {N p Ω} _ {P} _ sys i t ht => ?_⟩
  let Y (r : ℝ) (ω : Ω) := sys.reference r ω i
  let K := mollify j (planarNewton χ) ε
  let a (r : ℝ) (ω : Ω) := amplitude (meanSignal K (sys.density r) (Y r ω))
  have hnorm (y : Space 2) : ‖y‖^q ≤ (2:ℝ)^m*statePower q y := by
    apply (norm_even_power_le_coordinates y m).trans
    simp only [Nat.cast_ofNat]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left zero_le_one
  have growth (r : ℝ) (hr : r ∈ Icc 0 T) (ω : Ω) : |a r ω|^q ≤ G*statePower q (Y r ω) := by
    let y := Y r ω
    have law := sys.marginal i r hr
    have hme : Measurable (sys.density r) := sys.density_measurable.comp (measurable_const.prodMk measurable_id)
    have hm₂ : AEStronglyMeasurable (fun z : Space 2 => ‖z‖^2) (densityLaw (sys.density r)) := by fun_prop
    obtain ⟨hin,hbound⟩ := second hε hε₁ sys i r hr
    have hilaw : Integrable (fun z => ‖z‖^2) (densityLaw (sys.density r)) := by
      rw [← law.map_eq]; exact (integrable_map_measure (law.map_eq.symm ▸ hm₂) law.aemeasurable).mpr hin
    have he := (law.integral_comp hm₂).trans (densityLaw_moment_eq hme (sys.density_nonneg r hr) _)
    have hb := planar_diffusion_second_moment j hε hε₁ hχ hmax (sys.density_nonneg r hr) (sys.density_mass r hr)
      ((densityLaw_integrable_iff hme (sys.density_nonneg r hr) _).mp hilaw) y (sys.mean_integrable r hr y)
    have hb' : (a r ω)^2 ≤ A*(1+‖y‖^2) := by
      rw [← he] at hb; dsimp only [A,a,K,Y,y,Function.comp_apply] at *; nlinarith [mul_nonneg hB (sq_nonneg ‖sys.reference r ω i‖)]
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hb' (m+1)
    rw [← pow_mul,mul_pow,show 2*(m+1)=q by dsimp [q]; omega] at hpow
    have hsplit := one_add_pow_bound (‖y‖^2) (sq_nonneg _) (m+1)
    rw [← pow_mul,show 2*(m+1)=q by dsimp [q]; omega] at hsplit
    rw [abs_of_nonneg (show 0 ≤ a r ω from sqrt_nonneg _)]
    apply hpow.trans
    have hstate := add_le_add (statePower_one_le q y) (hnorm y)
    have hz := mul_le_mul_of_nonneg_left (hsplit.trans (mul_le_mul_of_nonneg_left hstate (by positivity))) (pow_nonneg hA.le (m+1))
    dsimp only [G]; apply hz.trans_eq; ring
  have clock (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᶠ n in atTop, meshIntegral (fun _ => G) r n ≤ T*G := by
    filter_upwards with n
    simp only [meshIntegral,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    exact mul_le_mul_of_nonneg_right hr.2 hG
  have hinit := sys.initial_statePower i (statePower_of_moments hu hp mass mom q)
  have est := sys.solution_growth_moment i (2*m) (show Even (2*m+2) from ⟨m+1,by omega⟩) (sys.reference_eq i)
    (fun _ _ _ => sqrt_nonneg _) (sys.mean_amplitude_adapted i) (sys.adapted_reference i)
    (sys.initial.mono fun ω hw => (hw i).2) (fun _ => G) (fun _ _ => hG) growth hinit.1 (mul_nonneg hT.le hG) clock ht
  have hbound : (∫ ω, statePower q (Y t ω) ∂P) ≤ H := by
    simpa only [H,M,q,Nat.cast_ofNat,hinit.2] using est.2
  exact sys.reference_weight_moment i t ht m est.1 hbound

end SignalDiffusion
