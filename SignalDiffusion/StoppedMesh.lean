module

public import SignalDiffusion.PrefixLimit
public import SignalDiffusion.Synchronous
public import SignalDiffusion.StoppedMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Use one fine mesh to read a solution at a random endpoint of a finite
coarse grid. No independence of the selector and the noise is required. -/
theorem probability_limit_finite_choice {Ω E I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Fintype I] {P : Measure Ω}
    {Y : I → ℕ → Ω → E} {X : I → Ω → E}
    (h : ∀ j, TendstoInMeasure P (Y j) atTop (X j)) (pick : Ω → I) :
    TendstoInMeasure P (fun n ω => Y (pick ω) n ω) atTop (fun ω => X (pick ω) ω) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have hl := tendsto_finsetSum univ (fun j _ => tendstoInMeasure_iff_norm.mp (h j) ε hε)
  simp only [sum_const_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  apply le_trans _ (measure_iUnion_fintype_le P fun j => {ω | ε ≤ ‖Y j n ω-X j ω‖})
  exact measure_mono fun ω hw => mem_iUnion.mpr ⟨pick ω,hw⟩

def leftSum {Ω : Type*} (W : ℝ → Ω → ℝ) (a : ℝ → Ω → ℝ)
    (h : ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range l, a ((j:ℝ)*h) ω * (W (((j+1:ℕ):ℝ)*h) ω-W ((j:ℝ)*h) ω)

def Coupling.amplitudeError {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (i : Fin N) (r : ℝ) (ω : Ω) : ℝ :=
  responseAmplitude response (batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K (sys.particle r ω) i) -
    responseAmplitude response (meanSignal K (sys.density r) (sys.reference r ω i))

theorem Coupling.amplitudeError_measurable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (i : Fin N) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Measurable[sys.filtration r] (sys.amplitudeError i r) :=
  (sys.batch_amplitude_adapted i r hr).sub (sys.mean_amplitude_adapted i r hr)

theorem Coupling.random_grid_displacement {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (v : ℕ) (pick : Ω → Fin (2^v+1)) :
    let s (j : Fin (2^v+1)) := (j.val:ℝ)*(t/2^v)
    let W := fun r : ℝ => sys.driver.noise i c r.toNNReal
    TendstoInMeasure P (fun n ω => leftSum W (sys.amplitudeError i) (t/(2:ℝ)^(n+v)) (2^n*(pick ω).val) ω)
      atTop (fun ω => (sys.particle (s (pick ω)) ω i-sys.reference (s (pick ω)) ω i) c) := by
  intro s W
  apply probability_limit_finite_choice (Y := fun j n ω => leftSum W (sys.amplitudeError i)
    (t/(2:ℝ)^(n+v)) (2^n*j.val) ω) (X := fun j ω => (sys.particle (s j) ω i-sys.reference (s j) ω i) c)
  intro j
  by_cases hj : j.val = 0
  · have he : (fun ω => (0 : ℝ)) =ᵐ[P] (fun ω => (sys.particle (s j) ω i-sys.reference (s j) ω i) c) := by
      filter_upwards [sys.initial] with ω hw
      simp [s,hj,(hw i).1,(hw i).2]
    simp only [hj,Nat.mul_zero,leftSum,range_zero,sum_empty]
    apply TendstoInMeasure.congr_right he
    intro ε hε
    simp [hε.not_ge]
  have hjv : j.val ≤ 2^v := Nat.le_of_lt_succ j.isLt
  have hX := sys.prefix_ito_limit i c (sys.particle_eq i) (fun _ _ _ => Real.sqrt_nonneg _)
    (sys.batch_amplitude_adapted i) ht htT v j.val (Nat.pos_of_ne_zero hj) hjv
  have hY := sys.prefix_ito_limit i c (sys.reference_eq i) (fun _ _ _ => Real.sqrt_nonneg _)
    (sys.mean_amplitude_adapted i) ht htT v j.val (Nat.pos_of_ne_zero hj) hjv
  have h := sub_in_probability hX hY
  dsimp only at h
  simpa only [leftSum,amplitudeError,sub_mul,sum_sub_distrib,PiLp.sub_apply,sub_sub_sub_cancel_right,W,s] using h

end SignalDiffusion
