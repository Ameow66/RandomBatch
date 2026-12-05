module

public import SignalDiffusion.LowerSignal
public import SignalDiffusion.LocalizedMoment
public import SignalDiffusion.BatchTransfer
public import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Passing the individual stochastic estimates through a common subsequence
preserves a bound on their sum. Bounding every label by the total separately
would introduce a factor equal to the number of labels. -/
theorem joint_moment_budget {ι : Type*} [Fintype ι] (F : ι → ℝ) (b : ℕ → ι → ℝ) {C Q : ℝ}
    (hC : 0 ≤ C) (hpos : ∀ n j, 0 ≤ b n j) (budget : ∃ᶠ n in atTop, ∑ j, b n j ≤ Q)
    (one : ∀ j B, 0 ≤ B → (∃ᶠ n in atTop, b n j ≤ B) → F j ≤ C*B) :
    ∑ j, F j ≤ C*Q := by
  let box := Icc (fun _ : ι => (0:ℝ)) (fun _ => Q)
  let A := box ∩ {z : ι → ℝ | ∑ j, z j ≤ Q}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hin : ∃ᶠ n in atTop, b n ∈ A := budget.mono fun n hn =>
    ⟨⟨hpos n,fun j => (single_le_sum (fun j _ => hpos n j) (mem_univ j)).trans hn⟩,hn⟩
  obtain ⟨z,hz,v,hv,hl⟩ := hA.tendsto_subseq' hin
  have hf (j : ι) : F j ≤ C*z j := by
    have hlim := (tendsto_pi_nhds.mp hl) j
    have hε (r : ℝ) (hr : 0 < r) := one j (z j+r) (add_nonneg (hz.1.1 j) hr.le)
      (hv.tendsto_atTop.frequently ((hlim.eventually_lt_const (lt_add_of_pos_right _ hr)).mono fun _ h => h.le).frequently)
    let e (n : ℕ) := 1/((n:ℝ)+1)
    have hlim' : Tendsto (fun n => C*(z j+e n)) atTop (𝓝 (C*z j)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := C)).mul
        ((tendsto_const_nhds (x := z j)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim' fun n => hε _ (by dsimp [e]; positivity)
  exact (sum_le_sum (fun j _ => hf j)).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hz.2 hC)

theorem norm_even_power_le_coordinates {d : ℕ} (x : Space d) (m : ℕ) :
    ‖x‖^(2*m+2) ≤ (d:ℝ)^m * ∑ c, |x c|^(2*m+2) := by
  have he : 2*m+2 = 2*(m+1) := by omega
  simp only [he,pow_mul,sq_abs,EuclideanSpace.real_norm_sq_eq]
  simpa using row_power (fun _ : Fin d => (1:ℝ)) (fun c => (x c)^2) m
    (fun _ => zero_le_one) (fun _ => sq_nonneg _)

def Coupling.stoppedMomentSum {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response) (a : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  let S := firstCrossing sys.particle sys.reference T a
  ∑ i, ∫ ω, ‖sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i‖^q ∂P

/-- All labels and coordinates, with a single total budget for the actual
amplitude differences before crossing. The constant depends only on the
dimension, the moment order and the observation time. -/
theorem Coupling.localized_stopped_sum {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (m : ℕ) {t a Q : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (ha : 0 ≤ a)
    (hi : ∀ i r, r ∈ Ico 0 t → Integrable (fun ω => if r < firstCrossing sys.particle sys.reference T a ω
      then |sys.amplitudeError i r ω|^(2*m+2) else 0) P)
    (budget : ∃ᶠ n in atTop, ∑ i, meshIntegral (sys.beforeMoment i a (2*m+2)) t n ≤ Q) :
    sys.stoppedMomentSum a (2*m+2) t ≤
      (d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*t)*gaussianMomentConstant (2*m))*Q := by
  let S := firstCrossing sys.particle sys.reference T a
  let V (i : Fin N) (ω : Ω) := sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i
  let C := Real.exp (gaussianMomentConstant (2*m)*t)*gaussianMomentConstant (2*m)
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (gaussianMomentConstant_nonneg _)
  have even : Even (2*m+2) := ⟨m+1,by omega⟩
  let F (i : Fin N) (c : Fin d) := ∫ ω, |V i ω c|^(2*m+2) ∂P
  let b (n : ℕ) (i : Fin N) := meshIntegral (sys.beforeMoment i a (2*m+2)) t n
  have hb (n : ℕ) (i : Fin N) : 0 ≤ b n i := by
    apply mul_nonneg (div_nonneg ht.le (by positivity))
    exact sum_nonneg fun j _ => integral_nonneg fun ω => by split <;> positivity
  have hcomp (c : Fin d) : ∑ i, F i c ≤ C*Q := by
    apply joint_moment_budget _ b hC hb budget
    intro i B hB hbudget
    exact (sys.localized_stopped_moment i c _ even ht htT a (hi i) hB hbudget).2
  have hf (i : Fin N) (c : Fin d) : Integrable (fun ω => |V i ω c|^(2*m+2)) P := by
    have hi := sys.stopped_moment_integrable ⟨ht.le,htT⟩ ha i (2*m+2)
    have hme := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp_aemeasurable
      (sys.stopped_displacement_measurable ⟨ht.le,htT⟩ a i)
    apply hi.mono' ((continuous_abs.measurable.comp_aemeasurable hme).pow_const _).aestronglyMeasurable
    filter_upwards with ω
    change ‖|V i ω c|^(2*m+2)‖ ≤ ‖V i ω‖^(2*m+2)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (V i ω) c) _
  have hnorm (i : Fin N) : (∫ ω, ‖V i ω‖^(2*m+2) ∂P) ≤ (d:ℝ)^m * ∑ c, F i c := by
    rw [← integral_finsetSum _ (fun c _ => hf i c),← integral_const_mul]
    exact integral_mono (sys.stopped_moment_integrable ⟨ht.le,htT⟩ ha i _)
      ((integrable_finsetSum _ (fun c _ => hf i c)).const_mul _) (fun ω => norm_even_power_le_coordinates (V i ω) m)
  apply (sum_le_sum (fun i _ => hnorm i)).trans
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (d:ℝ)^m * ∑ _c : Fin d, C*Q :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hcomp c) (by positivity)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]; dsimp [C]; ring

theorem Coupling.before_integrable_of_envelope {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (i : Fin N) (a : ℝ) (q : ℕ) {r : ℝ} (hr : r ∈ Ico 0 T) {D : Ω → ℝ}
    (hi : Integrable D P) (hD : ∀ᵐ ω ∂P, |sys.amplitudeError i r ω|^q ≤ D ω) :
    Integrable (fun ω => if r < firstCrossing sys.particle sys.reference T a ω
      then |sys.amplitudeError i r ω|^q else 0) P := by
  obtain ⟨B,hB,he⟩ := sys.observable_before_crossing hr.1 hr.2 a
  exact masked_power_integrable (sys.filtration.le _ _ hB)
    ((sys.amplitudeError_measurable i ⟨hr.1,hr.2.le⟩).mono (sys.filtration.le _) le_rfl) _
    (sys.continuous_paths.mono he) _ hi hD

theorem Coupling.stopped_sum_estimate {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (m : ℕ) {t a Q : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (ha : 0 ≤ a)
    (env : ∀ i, ∃ D : Ω → ℝ, Integrable D P ∧ (∀ᵐ ω ∂P, 0 ≤ D ω) ∧
      ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 t, |sys.amplitudeError i r ω|^(2*m+2) ≤ D ω)
    (budget : ∃ᶠ n in atTop, ∑ i, meshIntegral (sys.beforeMoment i a (2*m+2)) t n ≤ Q) :
    sys.stoppedMomentSum a (2*m+2) t ≤
      (d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*t)*gaussianMomentConstant (2*m))*Q := by
  apply sys.localized_stopped_sum m ht htT ha _ budget
  intro i r hr
  obtain ⟨D,hi,_,hD⟩ := env i
  exact sys.before_integrable_of_envelope i a _ ⟨hr.1,hr.2.trans_le htT⟩ hi
    (hD.mono fun ω hw => hw r ⟨hr.1,hr.2.le⟩)

end SignalDiffusion
