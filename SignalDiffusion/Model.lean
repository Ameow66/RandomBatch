module

public import RBMProof.System
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Adapted

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal
namespace SignalDiffusion
open RBMProof (Space Paths Batches DrivingData DrivingLaw Mollifier densityLaw)

def expResponse (v : ℝ) : ℝ := Real.exp (-v)

def responseAmplitude (g : ℝ → ℝ) (v : ℝ) : ℝ := Real.sqrt (2 + 2 * g v)

abbrev amplitude (v : ℝ) : ℝ := Real.sqrt (2 + 2 * Real.exp (-v))

def mollify {d : ℕ} (j : Mollifier d) (K : Space d → ℝ) (ε : ℝ) (x : Space d) : ℝ :=
  ∫ z, j.weight z * K (x - ε • z)

def batchMean {N p : ℕ} (layout : Batches N p) (π : Equiv.Perm (Fin N))
    (i : Fin N) (f : Fin N → ℝ) : ℝ :=
  ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ layout.partners π i, f j

def batchSignal {d N p : ℕ} (layout : Batches N p) (π : Equiv.Perm (Fin N))
    (K : Space d → ℝ) (x : Fin N → Space d) (i : Fin N) : ℝ :=
  batchMean layout π i fun j => K (x i - x j)

def meanSignal {d : ℕ} (K : Space d → ℝ) (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y, K (x - y) * u y

/-- Left-endpoint dyadic sums up to t. The Brownian increment is a vector,
and the integrand a scalar. The integration mesh is unrelated to the refresh mesh. -/
def itoSum {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℝ → Ω → E) (a : ℝ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) : E :=
  let step (j : ℕ) := t * (j : ℝ) / (2 : ℝ)^k
  ∑ j ∈ Finset.range (2^k), a (step j) ω • (W (step (j+1)) ω - W (step j) ω)

def dyadicLeft (t : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  t * (⌊(2:ℝ)^k * r / t⌋₊ : ℝ) / (2:ℝ)^k

/-- In addition to convergence of the stochastic sums we require the
integrands of those sums to approximate the coefficient in time-square norm.
This rules out changes confined to the sampling mesh affecting the solution. -/
structure SolvesIto {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (T : ℝ) (W : ℝ → Ω → E) (a : ℝ → Ω → ℝ) (X : ℝ → Ω → E)
    (ξ : Ω → E) : Prop where
  square_integrable : ∀ᵐ ω ∂P, IntegrableOn (fun r => (a r ω)^2) (Ioc 0 T)
  mesh_energy : ∀ t ∈ Icc 0 T, TendstoInMeasure P
    (fun k ω => ∫ r in Ioc 0 t, (a (dyadicLeft t k r) ω - a r ω)^2) atTop (fun _ => 0)
  sums : ∀ t ∈ Icc 0 T, TendstoInMeasure P (itoSum W a t) atTop (fun ω => X t ω - ξ ω)

local instance (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

structure Coupling (d N p : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (u₀ : Space d → ℝ) (Kε : Space d → ℝ) (τ T : ℝ) (response : ℝ → ℝ := expResponse) where
  layout : Batches N p
  driver : DrivingData d N Ω
  law : DrivingLaw driver P (densityLaw u₀)
  filtration : Filtration ℝ mΩ
  increments : ∀ i s t, 0 ≤ s → s ≤ t →
    Indep (filtration s) (MeasurableSpace.comap
      (fun ω => driver.brownian i t ω - driver.brownian i s ω) inferInstance) P
  particle : Paths d N Ω
  reference : Paths d N Ω
  density : ℝ → Space d → ℝ
  density_measurable : Measurable (Function.uncurry density)
  density_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ density t x
  density_mass : ∀ t ∈ Icc 0 T, ∫ x, density t x = 1
  mean_integrable : ∀ t ∈ Icc 0 T, ∀ x, Integrable (fun y => Kε (x-y) * density t y)
  marginal : ∀ i t, t ∈ Icc 0 T →
    HasLaw (fun ω => reference t ω i) (densityLaw (density t)) P
  reference_independent : iIndepFun (fun (i : Fin N) ω (t : ℝ) => reference t ω i) P
  reference_shuffle : IndepFun (fun ω (i : Fin N) (t : ℝ) => reference t ω i)
    (fun ω k => driver.shuffle k ω) P
  adapted_particle : ∀ i, Adapted filtration (fun t ω => particle t ω i)
  adapted_reference : ∀ i, Adapted filtration (fun t ω => reference t ω i)
  brownian_adapted : ∀ i, Adapted filtration (driver.brownian i)
  refresh_observed : ∀ k : ℕ, Measurable[filtration ((k:ℝ)*τ)] (driver.shuffle k)
  batch_amplitude_adapted : ∀ i t, t ∈ Icc 0 T → Measurable[filtration t]
    (fun ω => responseAmplitude response (batchSignal layout (driver.shuffle ⌊t/τ⌋₊ ω) Kε (particle t ω) i))
  mean_amplitude_adapted : ∀ i t, t ∈ Icc 0 T → Measurable[filtration t]
    (fun ω => responseAmplitude response (meanSignal Kε (density t) (reference t ω i)))
  continuous_paths : ∀ᵐ ω ∂P, ∀ i,
    ContinuousOn (fun t => particle t ω i) (Icc 0 T) ∧
    ContinuousOn (fun t => reference t ω i) (Icc 0 T)
  initial : ∀ᵐ ω ∂P, ∀ i, particle 0 ω i = driver.initial i ω ∧
    reference 0 ω i = driver.initial i ω
  particle_eq : ∀ i, SolvesIto P T (driver.brownian i)
    (fun t ω => responseAmplitude response (batchSignal layout (driver.shuffle ⌊t/τ⌋₊ ω) Kε (particle t ω) i))
    (fun t ω => particle t ω i) (driver.initial i)
  reference_eq : ∀ i, SolvesIto P T (driver.brownian i)
    (fun t ω => responseAmplitude response (meanSignal Kε (density t) (reference t ω i)))
    (fun t ω => reference t ω i) (driver.initial i)

def hit {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) (T a : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc 0 T, ∃ i, a ≤ ‖X t ω i - Y t ω i‖}

def RateWindow (d : ℕ) (ρ β α : ℝ) : Prop :=
  max α β < min ((ρ - max ((d:ℝ)-4) 0 * β) / 2) (ρ - ((d:ℝ)-2)*β)

theorem rateWindow_two {ρ β α : ℝ} (hρ : 0 < ρ) :
    RateWindow 2 ρ β α ↔ α < ρ/2 ∧ β < ρ/2 := by
  unfold RateWindow
  norm_num
  grind

theorem rateWindow_three {ρ β α : ℝ} :
    RateWindow 3 ρ β α ↔ α < ρ/2 ∧ β < ρ/2 := by
  unfold RateWindow
  norm_num
  grind

end SignalDiffusion
