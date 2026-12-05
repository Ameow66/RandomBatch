module

public import SignalDiffusion.BoundedResponse
public import SignalDiffusion.PlanarConcentration
public import SignalDiffusion.PlanarConfigurations

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier densityLaw)
universe w

/-- Bounded noise propagates polynomial moments without a restriction on the
potential strength. The moment constants are chosen before the finite system. -/
theorem bounded_response_reference_moments {u₀ K : Space 2 → ℝ} (j : Mollifier 2) {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x)
    (mass : (∫ x,u₀ x)=1) (mom : AllInitialMoments u₀) : UniformPlanarMoments.{w} u₀ K j T g := by
  intro m
  obtain ⟨B,_,hB,_,bound,_⟩ := hg.amplitude_bounds
  let q := 2*m+2
  let G := B^q
  have hG : 0 ≤ G := pow_nonneg hB q
  let M := ∫ y,statePower q y ∂densityLaw u₀
  let H := M*exp (gaussianMomentConstant (2*m)*(T+2*meshStateFactor 2 q*(T*G)))
  have hM : 0 ≤ M := integral_nonneg fun y => zero_le_one.trans (statePower_one_le _ y)
  have hH : 0 ≤ H := mul_nonneg hM (exp_pos _).le
  refine ⟨((2:ℝ)^m*(2+(2:ℝ)^m))*H,by positivity,?_⟩
  intro ε τ _ _ N p Ω _ P _ sys i t ht
  let Kε := mollify j K ε
  let Y (r : ℝ) (ω : Ω) := sys.reference r ω i
  let a (r : ℝ) (ω : Ω) := responseAmplitude g (meanSignal Kε (sys.density r) (Y r ω))
  have growth r (_hr : r ∈ Icc 0 T) (ω : Ω) : |a r ω|^q ≤ G*statePower q (Y r ω) := by
    rw [abs_of_nonneg (show 0 ≤ a r ω from sqrt_nonneg _)]
    exact (pow_le_pow_left₀ (sqrt_nonneg _) (bound _) q).trans
      (le_mul_of_one_le_right hG (statePower_one_le _ _))
  have clock (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᶠ n in atTop, meshIntegral (fun _ => G) r n ≤ T*G := by
    filter_upwards with n
    simp only [meshIntegral,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    exact mul_le_mul_of_nonneg_right hr.2 hG
  have initial := sys.initial_statePower i (statePower_of_moments hu hpos mass mom q)
  have est := sys.solution_growth_moment i (2*m) (show Even (2*m+2) from ⟨m+1,by omega⟩)
    (sys.reference_eq i) (fun _ _ _ => sqrt_nonneg _) (sys.mean_amplitude_adapted i) (sys.adapted_reference i)
    (sys.initial.mono fun ω hw => (hw i).2) (fun _ => G) (fun _ _ => hG) growth initial.1 (mul_nonneg hT.le hG) clock ht
  apply sys.reference_weight_moment i t ht m est.1
  simpa only [H,M,q,Nat.cast_ofNat,initial.2] using est.2

/-- Convert the three empirical planar tests into the two unweighted tests
needed by a globally Lipschitz amplitude. A strict exponent margin absorbs
the constant in the weighted signal bound. -/
theorem uniform_bounded_response_planar {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ ρ β α T : ℝ}
    (hχ : 0 < χ) {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) (hT : 0 < T)
    (hβ : 0 < β) (hα : 0 < α) (hβρ : β < ρ/2) (hαρ : α < ρ/2)
    (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x) (mass : (∫ x,u₀ x)=1) (mom : AllInitialMoments u₀) :
    UniformTrajectory.{w} u₀ (planarNewton χ) j ρ β α T g := by
  obtain ⟨θ,hb,hθ⟩ := exists_between (max_lt hαρ hβρ)
  obtain ⟨η,hθη,hη⟩ := exists_between hθ
  have hρ : 0 < ρ := by linarith
  obtain ⟨δ,hδ,hd⟩ := exists_between (show (0:ℝ) < min ((ρ-2*η)/8) (ρ/12) from lt_min (by linarith) (by linarith))
  have hd₁ := hd.trans_le (min_le_left ..)
  have hd₂ := hd.trans_le (min_le_right ..)
  obtain ⟨L,hL,slope⟩ := planar_mollified_slope j hχ
  apply uniform_from_bounded_response_rows hg hT (hα.trans ((le_max_left ..).trans_lt hb)) hb
  intro c D γ hc hγ
  obtain ⟨C,A,B,hC,_,hB,N₀,rows⟩ := planar_rows_of_moments (D := D) j hχ hβ hδ
    (by linarith : 4*δ+2*η<ρ) (by linarith) (by linarith) (by linarith)
    (bounded_response_reference_moments j hT hg hu hpos mass mom) hc hγ
  have large := ((tendsto_rpow_atTop (sub_pos.mpr hθη)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A
  obtain ⟨N₁,hlarge⟩ := eventually_atTop.mp large
  refine ⟨L*(1+4*C),B,by positivity,hB,max N₀ N₁,?_⟩
  intro N p hN hp hpN _ hbatch τ _ Ω _ P _ sys hdens
  let ε := (N:ℝ)^(-β)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : 0 < ε := rpow_pos_of_pos hn _
  let kernelSlope (z : Space 2) := L/max ‖z‖ ε
  have nn z : 0 ≤ kernelSlope z := div_nonneg hL.le ((norm_nonneg _).trans (le_max_left ..))
  refine ⟨kernelSlope,nn,(fun z => by simp [kernelSlope]),slope he,?_⟩
  intro r hr
  obtain ⟨E,prob,pass⟩ := rows N p ((le_max_left ..).trans hN) hp hpN hbatch sys hdens r hr
  refine ⟨E,prob,?_,?_⟩
  · intro ω hw i
    let Y := sys.reference r ω
    let sh := sys.driver.shuffle ⌊r/τ⌋₊ ω
    have gr := pass ω hw i
    apply le_trans _ (planar_weighted_row sys.layout hp sh Y he hL.le i gr.1 gr.2.1)
    apply sum_le_sum
    intro k _
    have nonneg : 0 ≤ rowWeight sys.layout sh kernelSlope Y i k := by
      unfold rowWeight; split <;> positivity
    exact le_mul_of_one_le_left nonneg (by linarith [positionWeight_one (Y i),positionWeight_one (Y k)])
  · intro ω hw i
    have gr := (pass ω hw i).2.2
    apply (le_mul_of_one_le_left (abs_nonneg _) (positionWeight_one _)).trans (gr.trans ?_)
    calc A*(N:ℝ)^(-η) ≤ (N:ℝ)^(η-θ)*(N:ℝ)^(-η) :=
           mul_le_mul_of_nonneg_right (hlarge N ((le_max_right ..).trans hN)) (rpow_nonneg hn.le _)
         _ = (N:ℝ)^(-θ) := by rw [← rpow_add hn]; congr 1; ring

end SignalDiffusion
