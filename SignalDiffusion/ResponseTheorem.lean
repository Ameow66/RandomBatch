module

public import SignalDiffusion.BoundedResponsePlanar
public import SignalDiffusion.Exponents
public import SignalDiffusion.MainTheorem

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped NNReal
namespace SignalDiffusion
open RBMProof (Space Mollifier)
universe w

/-- With bounded Lipschitz motility the planar logarithm allows every fixed
positive strength. All initial polynomial moments are required only there. -/
def BoundedResponseKernel {d : ℕ} (K u₀ : Space d → ℝ) : Prop :=
  NewtonianEnvelope K ∨ (d=2 ∧ ∃ χ : ℝ, 0 < χ ∧ K=newton χ ∧ AllInitialMoments u₀)

/-- Each alternative pairs its physical response and its raw potential
assumptions before quantifying over the coupled particle systems. -/
def ResponseKernelHypothesis {d : ℕ} (g : ℝ → ℝ) (K u₀ : Space d → ℝ) : Prop :=
  (g=expResponse ∧ KernelHypothesis K u₀) ∨ (BoundedLipschitzResponse g ∧ BoundedResponseKernel K u₀)

theorem expResponse_not_bounded : ¬BoundedLipschitzResponse expResponse := by
  rintro ⟨_,⟨M,upper⟩,_⟩
  have h := upper (-M)
  simp only [expResponse,neg_neg] at h
  linarith [Real.add_one_le_exp M]

theorem responseKernel_exponential_iff {d : ℕ} {K u₀ : Space d → ℝ} :
    ResponseKernelHypothesis expResponse K u₀ ↔ KernelHypothesis K u₀ :=
  ⟨fun h => h.elim And.right (fun hb => (expResponse_not_bounded hb.1).elim),fun h => Or.inl ⟨rfl,h⟩⟩

theorem uniform_trajectory_for_response {d : ℕ} (hd : 2 ≤ d) (u₀ K : Space d → ℝ) (j : Mollifier d)
    (g : ℝ → ℝ) {ρ β α T : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hβ : 0 < β) (hα : 0 < α) (win : SequentialRateWindow d ρ β α)
    (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x) (mass : (∫ x,u₀ x)=1)
    (hk : ResponseKernelHypothesis g K u₀) : UniformTrajectory.{w} u₀ K j ρ β α T g := by
  have hw := (sequentialRateWindow_iff hd hρ hβ).mp win
  rcases hk with ⟨rfl,kernel⟩ | ⟨hg,kernel⟩
  · exact paper_theorem d hd u₀ K j ρ β α T hT hρ hρ₁ hβ hα hw hu hpos mass kernel
  rcases kernel with h | ⟨rfl,χ,hχ,rfl,mom⟩
  · exact uniform_bounded_response_envelope hd u₀ j hg hT hβ hα hw h
  · have eq : newton (d := 2) χ = planarNewton χ := by funext x; simp [newton,planarNewton]
    rw [eq]
    obtain ⟨hαρ,hβρ⟩ := (rateWindow_two hρ).mp hw
    exact uniform_bounded_response_planar j hχ hg hT hβ hα hβρ hαρ hu hpos mass mom

/-- For a bounded Lipschitz potential the low-dimensional exponent range
holds in every dimension for either kind of response. -/
theorem uniform_lipschitz_kernel_for_response {d : ℕ} (u₀ : Space d → ℝ) {K : Space d → ℝ}
    (j : Mollifier d) {g : ℝ → ℝ} (hg : g=expResponse ∨ BoundedLipschitzResponse g)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x, |K x| ≤ M) {L : ℝ≥0} (lip : LipschitzWith L K)
    {ρ β α T : ℝ} (hT : 0 < T) (hα : 0 < α) (hβρ : β < ρ/2) (hαρ : α < ρ/2) :
    UniformTrajectory.{w} u₀ K j ρ β α T g := by
  rcases hg with rfl | h
  · exact uniform_bounded_lipschitz u₀ j hM bound lip hT hα (max_lt hαρ hβρ)
  · exact uniform_bounded_response_lipschitz_kernel u₀ j h hM bound lip hT hα hβρ hαρ

end SignalDiffusion
