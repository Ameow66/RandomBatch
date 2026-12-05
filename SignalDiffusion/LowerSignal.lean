module

public import SignalDiffusion.StoppedIto
public import SignalDiffusion.ConstantSignal
public import RBMProof.NearForceMass

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier Batches)

theorem mollify_lower {d : ℕ} (j : Mollifier d) {K : Space d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (lower : ∀ x, -M ≤ K x) (ε : ℝ) (x : Space d) : -M ≤ mollify j K ε x := by
  by_cases hi : Integrable (fun z => j.weight z*K (x-ε • z))
  · have h := integral_mono (j.integrable_weight.mul_const (-M)) hi
      (fun z => mul_le_mul_of_nonneg_left (lower _) (j.nonneg z))
    simpa only [integral_mul_const,j.mass,one_mul,mollify] using h
  · simpa only [mollify,integral_undef hi] using neg_nonpos.mpr hM

theorem batchSignal_lower {d N p : ℕ} (layout : Batches N p) (hp : 2 ≤ p) {K : Space d → ℝ}
    {L : ℝ} (hK : ∀ z, L ≤ K z) (π : Equiv.Perm (Fin N)) (x : Fin N → Space d) (i : Fin N) :
    L ≤ batchSignal layout π K x i := by
  rw [← batchSignal_constant layout hp π x i L]
  unfold batchSignal batchMean
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hK _) (by positivity)

theorem Coupling.meanSignal_lower {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T) {L : ℝ}
    (lower : ∀ z, L ≤ K z) {r : ℝ} (hr : r ∈ Icc 0 T) (x : Space d) :
    L ≤ meanSignal K (sys.density r) x := by
  have hi : Integrable (sys.density r) := Integrable.of_integral_ne_zero (by rw [sys.density_mass r hr]; norm_num)
  have h := integral_mono (hi.const_mul L) (sys.mean_integrable r hr x)
    (fun y => mul_le_mul_of_nonneg_right (lower _) (sys.density_nonneg r hr y))
  simpa only [integral_const_mul,sys.density_mass r hr,mul_one,meanSignal] using h

theorem amplitude_antitone : Antitone amplitude := by
  intro v w h
  unfold amplitude
  exact Real.sqrt_le_sqrt (by gcongr)

theorem Coupling.amplitudeError_bound {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T) {L : ℝ}
    (hp : 2 ≤ p) (lower : ∀ z, L ≤ K z) {r : ℝ} (hr : r ∈ Icc 0 T) (i : Fin N) (ω : Ω) :
    |sys.amplitudeError i r ω| ≤ amplitude L := by
  have hx := amplitude_antitone (batchSignal_lower sys.layout hp lower (sys.driver.shuffle ⌊r/τ⌋₊ ω) (sys.particle r ω) i)
  have hy := amplitude_antitone (sys.meanSignal_lower lower hr (sys.reference r ω i))
  have hx₀ : 0 ≤ amplitude (batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.particle r ω) i) := Real.sqrt_nonneg _
  have hy₀ : 0 ≤ amplitude (meanSignal K (sys.density r) (sys.reference r ω i)) := Real.sqrt_nonneg _
  change |amplitude _-amplitude _| ≤ amplitude L
  rw [abs_le]
  constructor <;> linarith

/-- In the bounded-below branch, the auxiliary integrable envelope in the
stopped stochastic estimate follows directly from the raw potential. -/
theorem stopped_moment_of_lower {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} (j : Mollifier d) {ε τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ (mollify j K ε) τ T) (hp : 2 ≤ p) {M : ℝ}
    (hM : 0 ≤ M) (lower : ∀ z, -M ≤ K z) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {t Q : ℝ} (ht : 0 < t) (htT : t ≤ T) (a : ℝ)
    (hQ : 0 ≤ Q) (budget : ∃ᶠ n in atTop, meshIntegral (sys.beforeMoment i a (k+2)) t n ≤ Q) :
    let S := firstCrossing sys.particle sys.reference T a
    let Z (ω : Ω) := |(sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i) c|^(k+2)
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ Real.exp (gaussianMomentConstant k*t)*gaussianMomentConstant k*Q :=
  sys.stopped_ito_moment i c k even ht htT a (integrable_const ((amplitude (-M))^(k+2)))
    (ae_of_all _ fun _ => pow_nonneg (Real.sqrt_nonneg _) _)
    (ae_of_all _ fun ω _ hr => pow_le_pow_left₀ (abs_nonneg _)
      (sys.amplitudeError_bound hp (mollify_lower j hM lower ε) ⟨hr.1,hr.2.trans htT⟩ i ω) _) hQ budget

end SignalDiffusion
