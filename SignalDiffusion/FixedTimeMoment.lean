module

public import SignalDiffusion.TimeClosure
public import SignalDiffusion.AmplitudeMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Integrate a fixed-time good-event bound against the law of the actual
coupled particles. The bad event may depend on the time being integrated. -/
theorem Coupling.beforeMoment_good {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) {r a B R M : ℝ} (hr : r ∈ Icc 0 T)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hR : 0 ≤ R) (hM : 0 ≤ M) (q : ℕ) (bad : Set Ω)
    (bound : ∀ i ω, |sys.amplitudeError i r ω|^q ≤ M)
    (good : ∀ᵐ ω ∂P, ω ∉ bad → r < firstCrossing sys.particle sys.reference T a ω →
      ∑ i, |sys.amplitudeError i r ω|^q ≤ B * ∑ i, ‖sys.particle r ω i-sys.reference r ω i‖^q+R) :
    ∑ i, sys.beforeMoment i a q r ≤ B*sys.stoppedMomentSum a q r+R+P.real bad*((N:ℝ)*M) := by
  classical
  let S := firstCrossing sys.particle sys.reference T a
  let Z (i : Fin N) (ω : Ω) := ‖sys.particle (min r (S ω)) ω i-sys.reference (min r (S ω)) ω i‖^q
  let F (i : Fin N) (ω : Ω) := if r < S ω then |sys.amplitudeError i r ω|^q else 0
  have seen : ∃ U : Set Ω, MeasurableSet U ∧ ∀ᵐ ω ∂P, (ω ∈ U ↔ r < S ω) := by
    rcases hr.2.eq_or_lt with he | h
    · refine ⟨∅,MeasurableSet.empty,ae_of_all _ fun ω => ?_⟩
      simp [he,not_lt_of_ge (firstCrossing_bounds (a := a) sys.particle sys.reference (hr.1.trans hr.2) ω).2,S]
    · obtain ⟨U,hU,hu'⟩ := sys.observable_before_crossing hr.1 h a
      exact ⟨U,sys.filtration.le _ _ hU,sys.continuous_paths.mono hu'⟩
  obtain ⟨U,hU,hseen⟩ := seen
  have hi (i : Fin N) : Integrable (F i) P :=
    masked_power_integrable hU ((sys.amplitudeError_measurable i hr).mono (sys.filtration.le _) le_rfl)
      _ hseen _ (integrable_const M) (ae_of_all _ (bound i))
  have hZ (i : Fin N) : Integrable (Z i) P := sys.stopped_moment_integrable hr ha i q
  let D := toMeasurable P bad
  have hD : MeasurableSet D := measurableSet_toMeasurable ..
  have hDM : Integrable (D.indicator (fun _ : Ω => (N:ℝ)*M)) P := (integrable_const _).indicator hD
  have hsum : (fun ω => ∑ i, F i ω) ≤ᵐ[P]
      (fun ω => B*(∑ i, Z i ω)+R+D.indicator (fun _ => (N:ℝ)*M) ω) := by
    filter_upwards [good] with ω hw
    have hbase : 0 ≤ B*(∑ i, Z i ω)+R :=
      add_nonneg (mul_nonneg hB (sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)) hR
    by_cases hz : ω ∈ D
    · rw [indicator_of_mem hz]
      apply le_trans _ (le_add_of_nonneg_left hbase)
      apply (sum_le_sum (g := fun _ : Fin N => M) ?_).trans_eq (by simp)
      intro i _
      dsimp [F]; split <;> first | exact bound i ω | exact hM
    · rw [indicator_of_notMem hz,add_zero]
      by_cases hs : r < S ω
      · simpa only [F,Z,ite_eq_left hs,min_eq_left hs.le] using hw (fun h => hz (subset_toMeasurable P bad h)) hs
      · simpa only [F,ite_eq_right hs,sum_const_zero] using hbase
  have hiTot := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    ((((integrable_finsetSum _ (fun i _ => hZ i)).const_mul B).add (integrable_const R)).add hDM) hsum
  change (∑ i, ∫ ω, F i ω ∂P) ≤ B*(∑ i, ∫ ω, Z i ω ∂P)+R+P.real bad*((N:ℝ)*M)
  convert hiTot using 1
  · exact (integral_finsetSum _ (fun i _ => hi i)).symm
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun ω => B*(∑ i, Z i ω)+R)
        (((integrable_finsetSum _ (fun i _ => hZ i)).const_mul B).add (integrable_const R)) hDM,
      integral_add (f := fun ω => B*∑ i, Z i ω) ((integrable_finsetSum _ (fun i _ => hZ i)).const_mul B) (integrable_const R),
      integral_const_mul,integral_finsetSum _ (fun i _ => hZ i),integral_indicator_const _ hD]
    simp [D,measureReal_def]

/-- The two row tests imply the source estimate for bounded-below
potentials, after integrating over the good and exceptional configurations. -/
def Coupling.amplitudeControl {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response) (bound gain : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, ∀ ω i, |sys.amplitudeError i r ω| ≤ bound ∧
    |sys.amplitudeError i r ω| ≤ gain*|batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.particle r ω) i -
      meanSignal K (sys.density r) (sys.reference r ω i)|

theorem Coupling.beforeMoment_controlled_rows {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) {r a ε bound gain C δ : ℝ} (hr : r ∈ Icc 0 T)
    (ha : 0 ≤ a) (hε : a ≤ ε) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hbound : 0 ≤ bound) (hgain : 0 ≤ gain) (control : sys.amplitudeControl bound gain) (slope : Space d → ℝ) (nn : ∀ z, 0 ≤ slope z)
    (sym : ∀ z, slope (-z) = slope z)
    (localBound : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ slope z * ‖h‖)
    (m : ℕ) (bad : Set Ω)
    (rows : ∀ ω ∉ bad, ∀ i, ∑ j, rowWeight sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) slope (sys.reference r ω) i j ≤ C)
    (noise : ∀ ω ∉ bad, ∀ i, |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.reference r ω) i -
      meanSignal K (sys.density r) (sys.reference r ω i)| ≤ δ) :
    let q := m+1
    let H := (gain*2)^q
    ∑ i, sys.beforeMoment i a q r ≤ (H*(2*C)^q)*sys.stoppedMomentSum a q r+
      H*((N:ℝ)*δ^q)+P.real bad*((N:ℝ)*bound^q) := by
  intro q H
  apply sys.beforeMoment_good hr ha (by dsimp [H]; positivity) (by dsimp [H]; positivity)
    (pow_nonneg hbound q) q bad
    (fun i ω => pow_le_pow_left₀ (abs_nonneg _) (control r hr ω i).1 _)
  filter_upwards [sys.continuous_paths,sys.initial] with ω hw h₀
  intro hg hs
  have near (i : Fin N) : ‖sys.particle r ω i-sys.reference r ω i‖ ≤ ε := by
    have h := displacement_at_stop_le hr ha hw (fun i => (h₀ i).1.trans (h₀ i).2.symm) i
    rw [min_eq_left hs.le] at h
    exact h.trans hε
  have he := amplitude_moment_of_signal_difference sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.density r)
    slope (sys.particle r ω) (sys.reference r ω) nn sym hC hδ near localBound (rows ω hg) (noise ω hg)
    hgain (fun i => (control r hr ω i).2) m
  simpa only [mul_add,← mul_assoc,amplitudeError,q,H] using he

theorem Coupling.exponential_amplitude_control {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T L : ℝ} (sys : Coupling d N p Ω P u₀ K τ T)
    (hp : 2 ≤ p) (lower : ∀ z, L ≤ K z) : sys.amplitudeControl (amplitude L) (Real.exp (-L/2)) :=
  fun _ hr ω i => ⟨sys.amplitudeError_bound hp lower hr i ω,
    amplitude_lipschitz_above (batchSignal_lower _ hp lower _ _ i) (sys.meanSignal_lower lower hr _)⟩

theorem Coupling.beforeMoment_from_rows {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T) {r a ε L C δ : ℝ} (hr : r ∈ Icc 0 T)
    (hp : 2 ≤ p) (ha : 0 ≤ a) (hε : a ≤ ε) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (lower : ∀ z, L ≤ K z) (slope : Space d → ℝ) (nn : ∀ z, 0 ≤ slope z)
    (sym : ∀ z, slope (-z) = slope z)
    (localBound : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ slope z * ‖h‖)
    (m : ℕ) (bad : Set Ω)
    (rows : ∀ ω ∉ bad, ∀ i, ∑ j, rowWeight sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) slope (sys.reference r ω) i j ≤ C)
    (noise : ∀ ω ∉ bad, ∀ i, |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.reference r ω) i -
      meanSignal K (sys.density r) (sys.reference r ω i)| ≤ δ) :
    let q := m+1
    let H := (Real.exp (-L/2)*2)^q
    ∑ i, sys.beforeMoment i a q r ≤ (H*(2*C)^q)*sys.stoppedMomentSum a q r+
      H*((N:ℝ)*δ^q)+P.real bad*((N:ℝ)*(amplitude L)^q) :=
  sys.beforeMoment_controlled_rows hr ha hε hC hδ (Real.sqrt_nonneg _) (Real.exp_pos _).le
    (sys.exponential_amplitude_control hp lower) slope nn sym localBound m bad rows noise

end SignalDiffusion
