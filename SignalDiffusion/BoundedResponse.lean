module

public import SignalDiffusion.BoundedBelowTheorem
public import SignalDiffusion.LipschitzTrajectory

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped NNReal
namespace SignalDiffusion
open RBMProof (Space Mollifier)
universe w

/-- Conditions on the motility response itself, before taking the square root
in the Brownian amplitude. -/
def BoundedLipschitzResponse (g : ℝ → ℝ) : Prop :=
  (∀ v, 0 ≤ g v) ∧ (∃ M : ℝ, ∀ v, g v ≤ M) ∧ ∃ L : ℝ≥0, LipschitzWith L g

theorem BoundedLipschitzResponse.amplitude_bounds {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ v, responseAmplitude g v ≤ B) ∧
      ∀ v w, |responseAmplitude g v-responseAmplitude g w| ≤ L*|v-w| := by
  obtain ⟨pos,⟨M,upper⟩,L,lip⟩ := hg
  refine ⟨sqrt (2+2*M),L,sqrt_nonneg _,L.coe_nonneg,fun v => sqrt_le_sqrt (by linarith [upper v]),?_⟩
  let A := responseAmplitude g
  have square (v) : (A v)^2=2+2*g v := sq_sqrt (by linarith [pos v])
  have one (v) : 1 ≤ A v := by
    have nonneg : 0 ≤ A v := sqrt_nonneg _
    nlinarith [square v,pos v]
  intro v w
  have identity : (A v-A w)*(A v+A w)=2*(g v-g w) := by nlinarith only [square v,square w]
  have h := congrArg abs identity
  rw [abs_mul,abs_of_nonneg (by linarith [one v,one w] : 0 ≤ A v+A w),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hlip := lip.dist_le_mul v w
  simp only [Real.dist_eq] at hlip
  change |A v-A w| ≤ _
  linarith only [h,hlip,mul_le_mul_of_nonneg_left (show 2 ≤ A v+A w by linarith [one v,one w]) (abs_nonneg (A v-A w))]

theorem Coupling.control_of_bounded_amplitude {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} {g : ℝ → ℝ} (sys : Coupling d N p Ω P u₀ K τ T g)
    {B L : ℝ} (bound : ∀ v, responseAmplitude g v ≤ B)
    (lip : ∀ v w, |responseAmplitude g v-responseAmplitude g w| ≤ L*|v-w|) :
    sys.amplitudeControl B L := by
  intro r _ ω i
  let x := batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.particle r ω) i
  let y := meanSignal K (sys.density r) (sys.reference r ω i)
  refine ⟨?_,lip x y⟩
  change |responseAmplitude g x-responseAmplitude g y| ≤ B
  have hx : 0 ≤ responseAmplitude g x := sqrt_nonneg _
  have hy : 0 ≤ responseAmplitude g y := sqrt_nonneg _
  exact abs_le.mpr ⟨by linarith only [bound y,hx],(sub_le_self _ hy).trans (bound x)⟩

theorem uniform_from_bounded_response_rows {d : ℕ} {u₀ K : Space d → ℝ} {j : Mollifier d}
    {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) {ρ β α θ T : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) (win : max α β < θ) (rows : ReferenceRowCriterion.{w} u₀ K j ρ β θ T g) :
    UniformTrajectory.{w} u₀ K j ρ β α T g := by
  obtain ⟨B,L,hB,hL,bound,lip⟩ := hg.amplitude_bounds
  exact uniform_from_controlled_rows hT hθ win hB hL (fun sys _ => sys.control_of_bounded_amplitude bound lip) rows

theorem uniform_bounded_response_envelope {d : ℕ} (hd : 2 ≤ d) (u₀ : Space d → ℝ) {K : Space d → ℝ}
    (j : Mollifier d) {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) {ρ β α T : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α) (win : RateWindow d ρ β α) (hk : NewtonianEnvelope K) :
    UniformTrajectory.{w} u₀ K j ρ β α T g := by
  obtain ⟨θ,_,hθ,hw,_,_,rows⟩ := newtonian_reference_rows (response := g) (T := T) hd u₀ j hβ hα win hk
  exact uniform_from_bounded_response_rows hg hT hθ hw rows

theorem uniform_bounded_response_lipschitz_kernel {d : ℕ} (u₀ : Space d → ℝ) {K : Space d → ℝ}
    (j : Mollifier d) {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x, |K x| ≤ M) {L : ℝ≥0} (lip : LipschitzWith L K)
    {ρ β α T : ℝ} (hT : 0 < T) (hα : 0 < α) (hβρ : β < ρ/2) (hαρ : α < ρ/2) :
    UniformTrajectory.{w} u₀ K j ρ β α T g := by
  obtain ⟨θ,hθ,win,rows⟩ := lipschitz_reference_rows (response := g) (T := T) u₀ j hM bound lip hα (max_lt hαρ hβρ)
  exact uniform_from_bounded_response_rows hg hT hθ win rows

end SignalDiffusion
