module

public import SignalDiffusion.Model
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace SignalDiffusion
open RBMProof (Space Mollifier)

def planarNewton (χ : ℝ) (x : Space 2) : ℝ := -(χ / (2 * Real.pi)) * Real.log ‖x‖

def newton {d : ℕ} (χ : ℝ) (x : Space d) : ℝ :=
  if d = 2 then -(χ / (2 * Real.pi)) * Real.log ‖x‖
  else χ * Real.Gamma ((d : ℝ)/2 - 1) / (4 * Real.pi ^ ((d : ℝ)/2)) *
    ‖x‖ ^ (2 - (d : ℝ))

def screened {d : ℕ} (χ : ℝ) (x : Space d) : ℝ :=
  if x = 0 then 0 else χ * ∫ r in Ioi (0 : ℝ),
    Real.exp (-r) * (4 * Real.pi * r)^(-(d : ℝ)/2) * Real.exp (-(‖x‖^2)/(4*r))

def NewtonianEnvelope {d : ℕ} (K : Space d → ℝ) : Prop :=
  ContDiffOn ℝ 1 K {x | x ≠ 0} ∧ ∃ C : ℝ, 0 < C ∧
  (∀ x, -C ≤ K x) ∧ (∀ x, 1 ≤ ‖x‖ → |K x| ≤ C ∧ ‖fderiv ℝ K x‖ ≤ C) ∧
  ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 →
    ‖fderiv ℝ K x‖ ≤ C * ‖x‖^(1-(d:ℝ)) ∧
    |K x| ≤ C * (if d = 2 then 1 + |Real.log ‖x‖| else ‖x‖^(2-(d:ℝ)))

def AllInitialMoments {d : ℕ} (u₀ : Space d → ℝ) : Prop :=
  ∀ m : ℕ, Integrable (fun x => ‖x‖^m * u₀ x)

def KernelHypothesis {d : ℕ} (K : Space d → ℝ) (u₀ : Space d → ℝ) : Prop :=
  NewtonianEnvelope K ∨ (d = 2 ∧ ∃ χ : ℝ, 0 < χ ∧ χ ≤ 4 * Real.pi ∧
    K = newton χ ∧ AllInitialMoments u₀)

universe u

structure SystemSequence (d : ℕ) (u₀ K : Space d → ℝ) (j : Mollifier d) (ρ β T : ℝ)
    (response : ℝ → ℝ := expResponse) where
  N : ℕ → ℕ
  p : ℕ → ℕ
  τ : ℕ → ℝ
  admissible : ∀ k, 2 ≤ p k ∧ p k ≤ N k ∧ p k ∣ N k ∧ 0 < τ k
  grows : Tendsto N atTop atTop
  batch_growth : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c * (N k : ℝ)^ρ ≤ ((p k-1 : ℕ) : ℝ)
  initial_measurable : Measurable u₀
  initial_nonneg : ∀ x, 0 ≤ u₀ x
  initial_mass : ∫ x, u₀ x = 1
  Ω : ℕ → Type u
  mΩ : ∀ k, MeasurableSpace (Ω k)
  P : ∀ k, @Measure (Ω k) (mΩ k)
  probability : ∀ k, @IsProbabilityMeasure _ (mΩ k) (P k)
  system : ∀ k, @Coupling d (N k) (p k) (Ω k) (mΩ k) (P k) u₀
    (mollify j K ((N k : ℝ)^(-β))) (τ k) T response
  density_bound : ∃ C : ℝ, ∀ k t, t ∈ Icc 0 T → ∀ᵐ x ∂volume,
    (system k).density t x ≤ C

def TrajectoryEstimate {d : ℕ} {u₀ K : Space d → ℝ} {j : Mollifier d} {ρ β T : ℝ}
    {response : ℝ → ℝ} (S : SystemSequence d u₀ K j ρ β T response) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
    letI := S.mΩ k
    (S.P k).real (hit (S.system k).particle (S.system k).reference T
      ((S.N k : ℝ)^(-α))) ≤ C * (S.N k : ℝ)^(-γ)

/-- Quantifying C and N₀ before N, p, τ and the coupling records uniformity
across different refresh schedules at a common density bound and growth prefactor. -/
def UniformTrajectory {d : ℕ} (u₀ K : Space d → ℝ) (j : Mollifier d) (ρ β α T : ℝ)
    (response : ℝ → ℝ := expResponse) : Prop :=
  ∀ c D γ : ℝ, 0 < c → 0 < γ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N p : ℕ, N₀ ≤ N → 2 ≤ p → p ≤ N → p ∣ N →
    c*(N:ℝ)^ρ ≤ ((p-1 : ℕ) : ℝ) → ∀ τ : ℝ, 0 < τ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Coupling d N p Ω P u₀ (mollify j K ((N:ℝ)^(-β))) τ T response),
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, S.density t x ≤ D) →
    P.real (hit S.particle S.reference T ((N:ℝ)^(-α))) ≤ C*(N:ℝ)^(-γ)

/-- PDF Theorem 2.1, as a proposition whose proof is the project objective. -/
def PaperTheorem : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (u₀ K : Space d → ℝ) (j : Mollifier d) (ρ β α T : ℝ),
    0 < T → 0 < ρ → ρ ≤ 1 → 0 < β → 0 < α → RateWindow d ρ β α →
    Measurable u₀ → (∀ x, 0 ≤ u₀ x) → (∫ x, u₀ x) = 1 →
    KernelHypothesis K u₀ → UniformTrajectory.{u} u₀ K j ρ β α T

theorem UniformTrajectory.along_sequence {d : ℕ} {u₀ K : Space d → ℝ} {j : Mollifier d}
    {ρ β α T : ℝ} {response : ℝ → ℝ} (h : UniformTrajectory.{u} u₀ K j ρ β α T response)
    (S : SystemSequence.{u} d u₀ K j ρ β T response) : TrajectoryEstimate S α := by
  intro γ hγ
  obtain ⟨c,hc,hgrow⟩ := S.batch_growth
  obtain ⟨D,hD⟩ := S.density_bound
  obtain ⟨C,hC,N₀,hbound⟩ := h c D γ hc hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hgrow,S.grows.eventually_ge_atTop N₀] with k hk hN
  let _ := S.mΩ k
  let _ := S.probability k
  obtain ⟨hp,hpN,hdvd,hτ⟩ := S.admissible k
  exact hbound _ _ hN hp hpN hdvd hk _ hτ (S.Ω k) (S.P k) (S.system k) (hD k)

end SignalDiffusion
