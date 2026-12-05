module

public import SignalDiffusion.FixedTimeMoment

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset
namespace SignalDiffusion
open RBMProof (Space)

def Coupling.beforePower {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T) (i : Fin N) (r a : ℝ)
    (q : ℕ) (ω : Ω) : ℝ :=
  if r < firstCrossing sys.particle sys.reference T a ω then |sys.amplitudeError i r ω|^q else 0

theorem Coupling.beforePower_integrable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T)
    (i : Fin N) {r : ℝ} (hr : r ∈ Icc 0 T) (a : ℝ) (q : ℕ) {D : Ω → ℝ} (hD : Integrable D P)
    (bound : ∀ᵐ ω ∂P, (sys.beforePower i r a q ω)^2 ≤ D ω) : Integrable (sys.beforePower i r a q) P := by
  have hg := sys.firstCrossing_aemeasurable (hr.1.trans hr.2) a
  have hm := continuous_abs.measurable.comp ((sys.amplitudeError_measurable i hr).mono (sys.filtration.le _) le_rfl)
  have hb : NullMeasurableSet {ω | r < firstCrossing sys.particle sys.reference T a ω} P :=
    nullMeasurableSet_lt aemeasurable_const hg
  have hme : AEMeasurable (sys.beforePower i r a q) P :=
    (hm.pow_const q).aemeasurable.indicator₀ hb
  apply ((integrable_const 1).add hD).mono' hme.aestronglyMeasurable
  filter_upwards [bound] with ω hw
  have hp : 0 ≤ sys.beforePower i r a q ω := by unfold beforePower; split <;> positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  change _ ≤ 1+D ω
  nlinarith only [hw,sq_nonneg (sys.beforePower i r a q ω-1)]

/-- Integrate a good-event estimate when the diffusion amplitudes may be
unbounded on the complement. The free positive level L trades its small
probability against a higher reference moment. -/
theorem Coupling.beforeMoment_exceptional {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T) {r a B R L : ℝ} (hr : r ∈ Icc 0 T)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 < L) (q : ℕ) (bad : Set Ω)
    {D : Ω → ℝ} (hd : Integrable D P) (hD : ∀ ω, 0 ≤ D ω)
    (bound : ∀ i, ∀ᵐ ω ∂P, (sys.beforePower i r a q ω)^2 ≤ D ω)
    (good : ∀ᵐ ω ∂P, ω ∉ bad → r < firstCrossing sys.particle sys.reference T a ω →
      ∑ i, |sys.amplitudeError i r ω|^q ≤ B*∑ i, ‖sys.particle r ω i-sys.reference r ω i‖^q+R) :
    ∑ i, sys.beforeMoment i a q r ≤ B*sys.stoppedMomentSum a q r+R+P.real bad*((N:ℝ)*L)+
      ((N:ℝ)/L)*(∫ ω,D ω ∂P) := by
  classical
  let S := firstCrossing sys.particle sys.reference T a
  let Z (i : Fin N) (ω : Ω) := ‖sys.particle (min r (S ω)) ω i-sys.reference (min r (S ω)) ω i‖^q
  let F (i : Fin N) := sys.beforePower i r a q
  let E := toMeasurable P bad
  have hE : MeasurableSet E := measurableSet_toMeasurable .. 
  let bump := E.indicator (fun _ : Ω => (N:ℝ)*L)
  have hInt : Integrable bump P := (integrable_const _).indicator hE
  have hi i : Integrable (F i) P := sys.beforePower_integrable i hr a q hd (bound i)
  have hz i : Integrable (Z i) P := sys.stopped_moment_integrable hr ha i q
  have hsum : (fun ω => ∑ i,F i ω) ≤ᵐ[P] (fun ω => B*(∑ i,Z i ω)+R+bump ω+((N:ℝ)/L)*D ω) := by
    filter_upwards [good,ae_all_iff.mpr bound] with ω hw hb
    have base : 0 ≤ B*(∑ i,Z i ω)+R := add_nonneg (mul_nonneg hB (sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)) hR
    have tail : 0 ≤ ((N:ℝ)/L)*D ω := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le) (hD ω)
    by_cases he : ω ∈ E
    · rw [show bump ω=(N:ℝ)*L from indicator_of_mem he _]
      have one (i : Fin N) : F i ω ≤ L+D ω/L := by
        have hsq := hb i
        change F i ω^2 ≤ D ω at hsq
        rw [add_comm L,← sub_le_iff_le_add,le_div_iff₀ hL]
        nlinarith only [hsq,sq_nonneg (F i ω-L),sq_nonneg (F i ω)]
      have ss := sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ => one i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
      simp only [div_eq_mul_inv] at ss ⊢
      linarith only [ss,base]
    · rw [show bump ω=0 from indicator_of_notMem he _,add_zero]
      apply le_trans _ (le_add_of_nonneg_right tail)
      by_cases hs : r < S ω
      · simpa only [F,beforePower,S,ite_eq_left hs,Z,min_eq_left hs.le] using hw (fun h => he (subset_toMeasurable P bad h)) hs
      · simp only [F,beforePower,S,ite_eq_right hs,sum_const_zero]; exact base
  have hmain := (((integrable_finsetSum univ (fun i _ => hz i)).const_mul B).add (integrable_const R)).add hInt
  have hcmp := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (hmain.add (hd.const_mul ((N:ℝ)/L))) hsum
  change (∑ i, ∫ ω,F i ω ∂P) ≤ B*(∑ i, ∫ ω,Z i ω ∂P)+R+P.real bad*((N:ℝ)*L)+_
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_finsetSum _ (fun i _ => hz i)]
  apply hcmp.trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (f := fun ω => B*(∑ i,Z i ω)+R+bump ω) hmain (hd.const_mul _),
    integral_add (f := fun ω => B*(∑ i,Z i ω)+R) (((integrable_finsetSum _ (fun i _ => hz i)).const_mul B).add (integrable_const R)) hInt,
    integral_add (f := fun ω => B*∑ i,Z i ω) ((integrable_finsetSum _ (fun i _ => hz i)).const_mul B) (integrable_const R),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,show (∫ ω,bump ω ∂P)=P.real bad*((N:ℝ)*L) by
      dsimp only [bump]; rw [integral_indicator_const _ hE]; simp [E,measureReal_def]]

end SignalDiffusion
