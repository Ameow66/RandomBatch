module

public import SignalDiffusion.PlanarConfigurations
public import SignalDiffusion.PlanarConcentration
public import SignalDiffusion.ExceptionalMoment
public import SignalDiffusion.PlanarSlope

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset
namespace SignalDiffusion
open RBMProof (Space Mollifier densityLaw)

theorem planar_reference_amplitude {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ T : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hT : 0 < T)
    (hi : Integrable (statePower 2) (densityLaw u₀)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε τ : ℝ}, 0 < ε → ε ≤ 1 → ∀ {N p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (_i : Fin N)
    (r : ℝ), r ∈ Icc 0 T → ∀ x, amplitude (meanSignal (mollify j (planarNewton χ) ε) (sys.density r) x) ≤ D*positionWeight x := by
  obtain ⟨B,hB,second⟩ := planar_uniform_second j hχ hmax hT hi
  let D := 8+6*B
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨D,zero_le_one.trans hD,fun {ε τ} hε hε₁ {N p Ω} _ {P} _ sys i r hr x => ?_⟩
  have law := sys.marginal i r hr
  have hme : Measurable (sys.density r) := sys.density_measurable.comp (measurable_const.prodMk measurable_id)
  have hm₂ : AEStronglyMeasurable (fun z : Space 2 => ‖z‖^2) (densityLaw (sys.density r)) := by fun_prop
  obtain ⟨hin,hbound⟩ := second hε hε₁ sys i r hr
  have hilaw : Integrable (fun z => ‖z‖^2) (densityLaw (sys.density r)) := by
    rw [← law.map_eq]; exact (integrable_map_measure (law.map_eq.symm ▸ hm₂) law.aemeasurable).mpr hin
  have he := (law.integral_comp hm₂).trans (densityLaw_moment_eq hme (sys.density_nonneg r hr) _)
  have hb := planar_diffusion_second_moment j hε hε₁ hχ hmax (sys.density_nonneg r hr) (sys.density_mass r hr)
    ((densityLaw_integrable_iff hme (sys.density_nonneg r hr) _).mp hilaw) x (sys.mean_integrable r hr x)
  rw [← he] at hb
  apply (sq_le_sq₀ (show 0 ≤ amplitude _ from sqrt_nonneg _) (mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans (positionWeight_one _)))).mp
  rw [mul_pow]; apply hb.trans
  have hd2 : D ≤ D^2 := by nlinarith [sq_nonneg (D-1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd2 (sq_nonneg _))
  dsimp only [D,positionWeight,Function.comp_apply] at *
  nlinarith only [hbound,norm_nonneg x,mul_nonneg hB (sq_nonneg ‖x‖),mul_nonneg hB (norm_nonneg x)]

/-- At each time only the reference configuration is tested. Bad rows are
charged to a higher reference moment before the common first exit. -/
theorem planar_stopped_bound (m : ℕ) {T χ C A B D M L : ℝ} (j : Mollifier 2)
    (hT : 0 < T) (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {u₀ : Space 2 → ℝ} {τ ε a z : ℝ}
      (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T),
      0 < N → 2 ≤ p → 0 ≤ a → a ≤ ε → 0 < ε → ε ≤ 1 → 0 < z →
      let q := 2*m+2
      (∀ r ∈ Icc 0 T, ∀ _i : Fin N, ∀ x, amplitude (meanSignal (mollify j (planarNewton χ) ε) (sys.density r) x) ≤ D*positionWeight x) →
      (∀ z h, ‖h‖ ≤ 2*ε → |mollify j (planarNewton χ) ε (z+h)-mollify j (planarNewton χ) ε z| ≤ (L/max ‖z‖ ε)*‖h‖) →
      (∀ r ∈ Icc 0 T, ∀ i : Fin N, Integrable (fun ω => (positionWeight (sys.reference r ω i))^(4*q)) P ∧
        (∫ ω,(positionWeight (sys.reference r ω i))^(4*q) ∂P) ≤ M) →
      sys.planarRows ε C (A*z) (B*((z^q)^2/(N:ℝ))) →
      Integrable (stoppedSum sys.particle sys.reference T a q) P ∧
        (∫ ω,stoppedSum sys.particle sys.reference T a q ω ∂P) ≤ H*((N:ℝ)*z^q) := by
  let q := 2*m+2
  let W := 6+32*C+D
  let J := L*(1+4*C)
  let F := (W*2)^q*(2*J)^q
  let U := (W*2)^q*A^q
  let E := (6+D)^(2*q)
  let R := U+B+E*M
  let G := 1+(2:ℝ)^(m+1)*(exp (gaussianMomentConstant (2*m)*T)*gaussianMomentConstant (2*m))
  let H := 2*(G*T*R)*exp (2*(G*(F+1))*T)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc := gaussianMomentConstant_nonneg (2*m)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H+1,by linarith,?_⟩
  intro N p Ω _ P _ u₀ τ ε a z sys hN hp ha haε hε hε₁ hz
  dsimp only
  intro mean slope moment rows
  let n : ℝ := N
  let v := z^q
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  have hv : 0 < v := pow_pos hz q
  let S := firstCrossing sys.particle sys.reference T a
  let Denv (r : ℝ) (ω : Ω) := E*∑ i, (positionWeight (sys.reference r ω i))^(4*q)
  have hInt r (hr : r ∈ Icc 0 T) : Integrable (Denv r) P :=
    (integrable_finsetSum univ (fun i _ => (moment r hr i).1)).const_mul E
  have nonneg r ω : 0 ≤ Denv r ω :=
    mul_nonneg hE (sum_nonneg fun i _ => pow_nonneg (zero_le_one.trans (positionWeight_one _)) _)
  have close r (hr : r ∈ Icc 0 T) : ∀ᵐ ω ∂P, r < S ω → ∀ i, ‖sys.particle r ω i-sys.reference r ω i‖ ≤ a := by
    filter_upwards [sys.continuous_paths,sys.initial] with ω hw h0 hs i
    have h := displacement_at_stop_le hr ha hw (fun i => (h0 i).1.trans (h0 i).2.symm) i
    change r < firstCrossing sys.particle sys.reference T a ω at hs
    simpa only [min_eq_left hs.le] using h
  have env r (hr : r ∈ Icc 0 T) (i : Fin N) : ∀ᵐ ω ∂P, (sys.beforePower i r a q ω)^2 ≤ Denv r ω := by
    filter_upwards [close r hr] with ω hh
    by_cases hs : r < S ω
    · have h := planar_exceptional_power sys.layout hp (sys.driver.shuffle ⌊r/τ⌋₊ ω) j hχ hmax hε hε₁ hD
        (sys.density r) (sys.particle r ω) (sys.reference r ω) (fun k => ((hh hs k).trans haε).trans hε₁) i (mean r hr i _) (2*q)
      change r < firstCrossing sys.particle sys.reference T a ω at hs
      simp only [Coupling.beforePower,ite_eq_left hs,← pow_mul]
      simpa only [Denv,E,Coupling.amplitudeError,show responseAmplitude expResponse = amplitude from rfl,
        Nat.mul_comm q 2,show 2*(2*q)=4*q by omega] using h
    · change ¬r < firstCrossing sys.particle sys.reference T a ω at hs
      simpa only [Coupling.beforePower,ite_eq_right hs,zero_pow (by decide : 2≠0)] using nonneg r ω
  have source r (hr : r ∈ Icc 0 T) :
      ∑ i, sys.beforeMoment i a q r ≤ F*sys.stoppedMomentSum a q r+R*(n*v) := by
    obtain ⟨bad,hprob,passed⟩ := rows r hr
    have good : ∀ᵐ ω ∂P, ω ∉ bad → r < S ω →
        ∑ i, |sys.amplitudeError i r ω|^q ≤ F*∑ i, ‖sys.particle r ω i-sys.reference r ω i‖^q+U*(n*v) := by
      filter_upwards [close r hr] with ω hh hω hs
      let Y := sys.reference r ω
      let X := sys.particle r ω
      let sh := sys.driver.shuffle ⌊r/τ⌋₊ ω
      let w (i : Fin N) := positionWeight (Y i)
      have gr := passed ω hω
      have hw (i : Fin N) : 0 ≤ w i := zero_le_one.trans (positionWeight_one _)
      have near (i : Fin N) : ‖X i-Y i‖ ≤ ε := (hh hs i).trans haε
      have fb := weighted_amplitude_feedback sys.layout sh (mollify j (planarNewton χ) ε) (sys.density r)
        (fun y => L/max ‖y‖ ε) X Y w hw (fun y => div_nonneg hL ((norm_nonneg _).trans (le_max_left ..)))
        (fun y => by rw [norm_neg]) hJ hW (mul_nonneg hA hz.le) near slope
        (fun i => planar_weighted_row sys.layout hp sh Y hε hL i (gr i).1 (gr i).2.1)
        (fun i => (gr i).2.2)
        (fun i => (planar_good_batch_bound sys.layout hp sh j hχ hmax hε hε₁ hC X Y
          (fun k => (near k).trans hε₁) i (gr i).1).trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (hw i)))
        (fun i => (mean r hr i _).trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (hw i))) (2*m+1)
      apply fb.trans_eq
      change (W*2)^q*((2*J)^q*(∑ i, ‖X i-Y i‖^q)+n*(A*z)^q) = _
      rw [mul_pow A z]; dsimp only [F,U,v]; ring
    let l := n/v
    have hl : 0 < l := div_pos hn hv
    have h := sys.beforeMoment_exceptional hr ha hF (mul_nonneg hU (mul_nonneg hn.le hv.le)) hl q bad (hInt r hr) (nonneg r) (env r hr) good
    have ed : (∫ ω,Denv r ω ∂P) ≤ E*(n*M) := by
      unfold Denv
      rw [integral_const_mul,integral_finsetSum univ (fun i _ => (moment r hr i).1)]
      have hsum := sum_le_sum (s := univ) (fun i _ => (moment r hr i).2)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      exact mul_le_mul_of_nonneg_left hsum hE
    have prob := mul_le_mul_of_nonneg_right hprob (mul_nonneg hn.le hl.le)
    have tail := mul_le_mul_of_nonneg_left ed (div_nonneg hn.le hl.le)
    have e₁ : B*(v^2/n)*(n*l)=B*(n*v) := by dsimp only [l]; field_simp
    have e₂ : n/l*(E*(n*M))=(E*M)*(n*v) := by dsimp only [l]; field_simp
    change P.real bad*(n*l) ≤ B*(v^2/n)*(n*l) at prob
    rw [e₁] at prob
    rw [e₂] at tail
    change _ ≤ F*_+U*(n*v)+P.real bad*(n*l)+(n/l)*_ at h
    dsimp only [R]; linarith only [h,prob,tail]
  have ht := sys.localized_time_closure m hT ha hF (mul_nonneg hR (mul_nonneg hn.le hv.le))
    (fun i r hr => sys.beforePower_integrable i ⟨hr.1,hr.2.le⟩ a q (hInt r ⟨hr.1,hr.2.le⟩) (env r ⟨hr.1,hr.2.le⟩ i)) source
  have eq (ω : Ω) : min T (S ω) = S ω := min_eq_right (firstCrossing_bounds _ _ hT.le ω).2
  have hi (i : Fin N) : Integrable (fun ω => ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q) P := by
    simpa only [S,eq] using sys.stopped_moment_integrable (t := T) ⟨hT.le,le_rfl⟩ ha i q
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  change (∫ ω, ∑ i, ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q ∂P) ≤ (H+1)*(n*v)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he : sys.stoppedMomentSum a q T =
      ∑ i, ∫ ω, ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q ∂P := by
    change (∑ i, ∫ ω, ‖sys.particle (min T (S ω)) ω i-sys.reference (min T (S ω)) ω i‖^q ∂P) = _
    simp only [eq]
  rw [← he]; apply ht.trans
  change 2*(G*T*(R*(n*v)))*exp (2*(G*(F+1))*T) ≤ (H+1)*(n*v)
  dsimp only [H]; linarith only [mul_nonneg hn.le hv.le]

end SignalDiffusion
