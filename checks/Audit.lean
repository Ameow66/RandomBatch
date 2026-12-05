import SignalDiffusion

open SignalDiffusion MeasureTheory

-- These declarations expose the quantifiers and the inputs to the equations.
#print PaperTheorem
#print UniformTrajectory
#print Coupling.particle_eq
#print Coupling.reference_eq
#print SolvesIto
#print BoundedLipschitzResponse
#print BoundedResponseKernel
#print ResponseKernelHypothesis
#print SequentialRateWindow
#check UniformTrajectory.along_sequence

universe w

example : PaperTheorem.{w} := paper_theorem

-- In four dimensions β=ρ/4 belongs to the first branch. Above that
-- transition the strict upper bound for α is ρ−2β.
example : SequentialRateWindow 4 1 (1/4) (49/100) := by norm_num [SequentialRateWindow]
example : ¬SequentialRateWindow 4 1 (1/4) (1/2) := by norm_num [SequentialRateWindow]
example : SequentialRateWindow 4 1 (3/10) (39/100) := by norm_num [SequentialRateWindow]
example : ¬SequentialRateWindow 4 1 (3/10) (2/5) := by norm_num [SequentialRateWindow]

-- Check the probability event, exponents and order of all quantifiers
-- directly, without using PaperTheorem, UniformTrajectory, RateWindow or hit
-- to state the conclusion.
example (d : ℕ) (hd : 2 ≤ d) (u₀ K : RBMProof.Space d → ℝ) (j : RBMProof.Mollifier d)
    (ρ β α T : ℝ) (hT : 0 < T) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hβ : 0 < β) (hα : 0 < α)
    (win : max α β < min ((ρ-max ((d:ℝ)-4) 0*β)/2) (ρ-((d:ℝ)-2)*β))
    (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x) (mass : (∫ x,u₀ x)=1)
    (kernel : KernelHypothesis K u₀) (c D γ : ℝ) (hc : 0 < c) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ p → p ≤ N → p ∣ N →
    c*(N:ℝ)^ρ ≤ ((p-1:ℕ):ℝ) → ∀ τ : ℝ, 0 < τ → ∀ (Ω : Type w) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : Coupling d N p Ω P u₀ (mollify j K ((N:ℝ)^(-β))) τ T),
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume, sys.density t x ≤ D) →
    P.real {ω | ∃ t ∈ Set.Icc 0 T, ∃ i : Fin N, (N:ℝ)^(-α) ≤ ‖sys.particle t ω i-sys.reference t ω i‖}
      ≤ C*(N:ℝ)^(-γ) :=
  paper_theorem d hd u₀ K j ρ β α T hT hρ hρ₁ hβ hα win hu hpos mass kernel c D γ hc hγ

-- Independent type checks of the kernel results and the completed special case.
example {d : ℕ} (hd : 3 ≤ d) {χ : ℝ} (hχ : 0 < χ) :
    NewtonianEnvelope (newton (d := d) χ) := newton_envelope hd hχ

example {d : ℕ} (hd : 2 ≤ d) {χ : ℝ} (hχ : 0 < χ) :
    NewtonianEnvelope (screened (d := d) χ) := screened_envelope hd hχ

example {u₀ : RBMProof.Space 2 → ℝ} {χ : ℝ} (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi)
    (h : AllInitialMoments u₀) : KernelHypothesis (planarNewton χ) u₀ :=
  planar_newton_hypothesis hχ hmax h

example {d : ℕ} {u₀ : RBMProof.Space d → ℝ} {j : RBMProof.Mollifier d}
    (c ρ β α T : ℝ) (hT : 0 ≤ T) : UniformTrajectory u₀ (fun _ => c) j ρ β α T :=
  constant_uniform c hT

#check synchronous_difference
#check sampling_all_labels
#check amplitude_moment_on_good
#check trajectory_of_stopped_moments
#check uniform_of_stopped_moments
#check Coupling.synchronous_moment
#check Coupling.mesh_energy_tendsto
#check Coupling.observable_before_crossing
#check displacement_at_stop_le
#check Coupling.stopped_moment_integrable
#check Coupling.stopped_ito_moment
#check stopped_moment_of_lower
#check Coupling.stopped_sum_estimate
#check moment_gronwall
#check Coupling.beforeMoment_from_rows
#check uniform_from_reference_rows

example {d : ℕ} (u₀ K : RBMProof.Space d → ℝ) (j : RBMProof.Mollifier d)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ z, |K z| ≤ M) {L : NNReal} (hlip : LipschitzWith L K)
    {ρ β α T : ℝ} (hT : 0 < T) (hα : 0 < α) (hwin : max α β < ρ/2) :
    UniformTrajectory u₀ K j ρ β α T :=
  uniform_bounded_lipschitz u₀ j hM hK hlip hT hα hwin

#print axioms newton_envelope
#print axioms screened_envelope
#print axioms planar_newton_hypothesis
#print axioms synchronous_difference
#print axioms sampling_all_labels
#print axioms sampling_polynomial
#print axioms sampling_exponents
#print axioms sampling_rate
#print axioms planar_newton_slope
#print axioms planar_far_weight
#print axioms amplitude_moment_on_good
#print axioms hit_nullMeasurable
#print axioms trajectory_of_stopped_moments
#print axioms uniform_of_stopped_moments
#print axioms constant_uniform

example {d : ℕ} (hd : 2 ≤ d) (u₀ K : RBMProof.Space d → ℝ) (j : RBMProof.Mollifier d)
    {ρ β α T : ℝ} (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α) (win : RateWindow d ρ β α)
    (hk : NewtonianEnvelope K) : UniformTrajectory u₀ K j ρ β α T :=
  uniform_newtonian_envelope hd u₀ j hT hβ hα win hk

example {d : ℕ} (hd : 3 ≤ d) (u₀ : RBMProof.Space d → ℝ) (j : RBMProof.Mollifier d)
    {χ ρ β α T : ℝ} (hχ : 0 < χ) (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α)
    (win : RateWindow d ρ β α) : UniformTrajectory u₀ (newton χ) j ρ β α T :=
  uniform_newton_high_dim hd u₀ j hχ hT hβ hα win

example {d : ℕ} (hd : 2 ≤ d) (u₀ : RBMProof.Space d → ℝ) (j : RBMProof.Mollifier d)
    {χ ρ β α T : ℝ} (hχ : 0 < χ) (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α)
    (win : RateWindow d ρ β α) : UniformTrajectory u₀ (screened χ) j ρ β α T :=
  uniform_screened hd u₀ j hχ hT hβ hα win

#print axioms uniform_newtonian_envelope
#print axioms uniform_newton_high_dim
#print axioms uniform_screened
#print axioms planar_weighted_mean
#print axioms Coupling.planar_clock_integrable
#print axioms planar_reference_moments
#print axioms planar_mollified_slope
#print axioms Coupling.localized_time_closure
#print axioms planar_reference_rows
#print axioms planar_stopped_bound
#print axioms uniform_planar_newton
#print axioms paper_theorem

-- This statement expands the assumptions on g, both exponents and the event.
-- In particular, χ is universally quantified before C and has no upper bound.
example (u₀ : RBMProof.Space 2 → ℝ) (j : RBMProof.Mollifier 2) (g : ℝ → ℝ)
    (hg : ∀ v, 0 ≤ g v) (M : ℝ) (hm : ∀ v, g v ≤ M) (L : NNReal) (hl : LipschitzWith L g)
    (χ ρ β α T : ℝ) (hχ : 0 < χ) (hT : 0 < T)
    (hβ : 0 < β) (hα : 0 < α) (hβρ : β < ρ/2) (hαρ : α < ρ/2)
    (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x) (mass : (∫ x,u₀ x)=1)
    (mom : ∀ m : ℕ, Integrable (fun x => ‖x‖^m*u₀ x)) (c D γ : ℝ) (hc : 0 < c) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ p → p ≤ N → p ∣ N →
    c*(N:ℝ)^ρ ≤ ((p-1:ℕ):ℝ) → ∀ τ : ℝ, 0 < τ → ∀ (Ω : Type w) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (fun x => -(χ/(2*Real.pi))*Real.log ‖x‖) ((N:ℝ)^(-β))) τ T g),
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume, sys.density t x ≤ D) →
    P.real {ω | ∃ t ∈ Set.Icc 0 T, ∃ i : Fin N, (N:ℝ)^(-α) ≤ ‖sys.particle t ω i-sys.reference t ω i‖}
      ≤ C*(N:ℝ)^(-γ) :=
  uniform_bounded_response_planar j hχ ⟨hg,⟨M,hm⟩,L,hl⟩ hT hβ hα hβρ hαρ hu hpos mass mom c D γ hc hγ

-- Inspect the physical equation for an arbitrary g before specializing the proof.
section
variable {d N p : ℕ} {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω}
  {u₀ K : RBMProof.Space d → ℝ} {τ T : ℝ} {g : ℝ → ℝ} (sys : Coupling d N p Ω P u₀ K τ T g)

example (i : Fin N) : SolvesIto P T (sys.driver.brownian i)
    (fun r ω => Real.sqrt (2+2*g (batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.particle r ω) i)))
    (fun r ω => sys.particle r ω i) (sys.driver.initial i) := sys.particle_eq i

example (i : Fin N) : SolvesIto P T (sys.driver.brownian i)
    (fun r ω => Real.sqrt (2+2*g (meanSignal K (sys.density r) (sys.reference r ω i))))
    (fun r ω => sys.reference r ω i) (sys.driver.initial i) := sys.reference_eq i
end

example {d : ℕ} (hd : 3 ≤ d) (u₀ : RBMProof.Space d → ℝ) {χ : ℝ} (hχ : 0 < χ)
    {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) : ResponseKernelHypothesis g (newton χ) u₀ :=
  Or.inr ⟨hg,Or.inl (newton_envelope hd hχ)⟩

example {d : ℕ} (hd : 2 ≤ d) (u₀ : RBMProof.Space d → ℝ) {χ : ℝ} (hχ : 0 < χ)
    {g : ℝ → ℝ} (hg : BoundedLipschitzResponse g) : ResponseKernelHypothesis g (screened χ) u₀ :=
  Or.inr ⟨hg,Or.inl (screened_envelope hd hχ)⟩

#print axioms uniform_trajectory_for_response
#print axioms uniform_bounded_response_planar
#print axioms uniform_lipschitz_kernel_for_response

-- Make an unexpected transitive axiom a failing audit, including sorryAx.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let checked := #[``newton_envelope, ``screened_envelope, ``planar_newton_hypothesis,
    ``planar_newton_slope, ``planar_far_weight, ``synchronous_difference, ``sampling_all_labels,
    ``sampling_polynomial, ``sampling_exponents, ``sampling_rate, ``amplitude_moment_on_good,
    ``Coupling.predictable_mesh_moment, ``moment_of_mesh_limit, ``Coupling.synchronous_moment,
    ``Coupling.mesh_energy_tail, ``Coupling.mesh_energy_tendsto, ``Coupling.observable_before_crossing,
    ``displacement_at_stop_le, ``Coupling.stopped_moment_integrable,
    ``Coupling.prefix_ito_limit, ``Coupling.random_grid_displacement, ``Coupling.stopped_ito_moment,
    ``stopped_moment_of_lower, ``Coupling.stopped_sum_estimate, ``moment_gronwall,
    ``Coupling.time_closure, ``Coupling.beforeMoment_from_rows, ``stopped_bound_from_reference_rows,
    ``uniform_from_reference_rows, ``uniform_bounded_lipschitz,
    ``uniform_newtonian_envelope, ``uniform_newton_high_dim, ``uniform_screened,
    ``planar_weighted_mean, ``planar_log_comparison, ``Coupling.planar_clock_integrable,
    ``planar_reference_moments, ``planar_mollified_slope, ``Coupling.localized_time_closure,
    ``planar_reference_rows, ``planar_stopped_bound, ``uniform_planar_newton, ``paper_theorem,
    ``sequentialRateWindow_iff, ``responseKernel_exponential_iff, ``UniformTrajectory.along_sequence,
    ``bounded_response_reference_moments, ``uniform_bounded_response_planar,
    ``uniform_trajectory_for_response, ``uniform_lipschitz_kernel_for_response,
    ``hit_nullMeasurable, ``trajectory_of_stopped_moments, ``uniform_of_stopped_moments, ``constant_uniform]
  for decl in checked do
    for ax in (← collectAxioms decl) do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {decl}"
