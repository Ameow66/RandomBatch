module

public import SignalDiffusion.FixedTimeMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space Mollifier)

/-- Two reference-only tests at every deterministic time. The probability
allowance and both thresholds are explicit. -/
def Coupling.referenceRows {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (slope : Space d → ℝ) (C δ failure : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, ∃ bad : Set Ω, P.real bad ≤ failure ∧
    (∀ ω ∉ bad, ∀ i, ∑ j, rowWeight sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) slope (sys.reference r ω) i j ≤ C) ∧
    ∀ ω ∉ bad, ∀ i, |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.reference r ω) i -
      meanSignal K (sys.density r) (sys.reference r ω i)| ≤ δ

/-- Constants are chosen before the finite population and its refresh schedule. -/
theorem stopped_bound_from_controlled_rows (d m : ℕ) {T bound gain C A : ℝ} (hT : 0 < T)
    (hbound : 0 ≤ bound) (hgain : 0 ≤ gain) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ ε a δ : ℝ}
      (sys : Coupling d N p Ω P u₀ K τ T response), 0 ≤ a → a ≤ ε → 0 ≤ δ →
      sys.amplitudeControl bound gain → ∀ slope : Space d → ℝ, (∀ z, 0 ≤ slope z) → (∀ z, slope (-z) = slope z) →
      (∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ slope z * ‖h‖) →
      sys.referenceRows slope C δ (A*δ^(2*m+2)) →
      let Z := stoppedSum sys.particle sys.reference T a (2*m+2)
      Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ H*((N:ℝ)*δ^(2*m+2)) := by
  let q := 2*m+2
  let U := (gain*2)^q
  let M := bound^q
  let B := U*(2*C)^q
  let D := 1+(d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*T)*gaussianMomentConstant (2*m))
  let R := U+A*M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hM : 0 ≤ M := pow_nonneg hbound _
  have hB : 0 ≤ B := mul_nonneg hU (pow_nonneg (by positivity) _)
  have hR : 0 ≤ R := add_nonneg hU (mul_nonneg hA hM)
  have hc := gaussianMomentConstant_nonneg (2*m)
  have hD : 0 < D := by dsimp [D]; positivity
  let H := 2*(D*T*R)*Real.exp (2*(D*(B+1))*T)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H+1,by linarith,?_⟩
  intro N p Ω _ P _ u₀ K τ ε a δ sys ha hε hδ control slope nn sym ls rows Z
  let V := (N:ℝ)*δ^q
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ _)
  have env (i : Fin N) : ∃ f : Ω → ℝ, Integrable f P ∧ (∀ᵐ ω ∂P, 0 ≤ f ω) ∧
      ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, |sys.amplitudeError i r ω|^q ≤ f ω :=
    ⟨fun _ => M,integrable_const _,ae_of_all _ fun _ => hM,ae_of_all _ fun ω _ hr =>
      pow_le_pow_left₀ (abs_nonneg _) (control _ hr ω i).1 _⟩
  have source (r : ℝ) (hr : r ∈ Icc 0 T) :
      ∑ i, sys.beforeMoment i a q r ≤ B*sys.stoppedMomentSum a q r + R*V := by
    obtain ⟨bad,hp',hr',hn'⟩ := rows r hr
    have h := sys.beforeMoment_controlled_rows hr ha hε hC hδ hbound hgain control slope nn sym ls (2*m+1) bad hr' hn'
    have hprob := mul_le_mul_of_nonneg_right hp' (mul_nonneg (Nat.cast_nonneg N) hM)
    change _ ≤ B*sys.stoppedMomentSum a q r + U*V + P.real bad*((N:ℝ)*M) at h
    apply h.trans
    dsimp only [R,V,q] at *
    linarith only [hprob]
  have ht := sys.time_closure m hT ha hB (mul_nonneg hR hV) env source
  let S := firstCrossing sys.particle sys.reference T a
  have eq (ω : Ω) : min T (S ω) = S ω := min_eq_right (firstCrossing_bounds _ _ hT.le ω).2
  have hi (i : Fin N) : Integrable (fun ω => ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q) P := by
    simpa only [S,eq] using sys.stopped_moment_integrable (t := T) ⟨hT.le,le_rfl⟩ ha i q
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  change (∫ ω, ∑ i, ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q ∂P) ≤ (H+1)*V
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he : sys.stoppedMomentSum a q T =
      ∑ i, ∫ ω, ‖sys.particle (S ω) ω i-sys.reference (S ω) ω i‖^q ∂P := by
    change (∑ i, ∫ ω, ‖sys.particle (min T (S ω)) ω i-sys.reference (min T (S ω)) ω i‖^q ∂P) = _
    simp only [eq]
  rw [← he]
  apply ht.trans
  change 2*(D*T*(R*V))*Real.exp (2*(D*(B+1))*T) ≤ (H+1)*V
  dsimp only [H]; linarith only [hV]

theorem stopped_bound_from_reference_rows (d m : ℕ) {T L C A : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ ε a δ : ℝ}
      (sys : Coupling d N p Ω P u₀ K τ T), 2 ≤ p → 0 ≤ a → a ≤ ε → 0 ≤ δ →
      (∀ z, L ≤ K z) → ∀ slope : Space d → ℝ, (∀ z, 0 ≤ slope z) → (∀ z, slope (-z) = slope z) →
      (∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ slope z * ‖h‖) →
      sys.referenceRows slope C δ (A*δ^(2*m+2)) →
      let Z := stoppedSum sys.particle sys.reference T a (2*m+2)
      Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ H*((N:ℝ)*δ^(2*m+2)) := by
  obtain ⟨H,hH,est⟩ := stopped_bound_from_controlled_rows (response := expResponse) d m hT (Real.sqrt_nonneg _) (Real.exp_pos _).le hC hA
  exact ⟨H,hH,fun sys hp ha he hd lower => est sys ha he hd (sys.exponential_amplitude_control hp lower)⟩

end SignalDiffusion
