module

public import SignalDiffusion.StoppedMesh

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- First grid index at or after the capped observation time. -/
def crossingIndex {Ω : Type*} (S : Ω → ℝ) (t : ℝ) (ht : 0 < t) (v : ℕ) (ω : Ω) : Fin (2^v+1) :=
  ⟨⌈min t (S ω)/(t/2^v)⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
    rw [div_le_iff₀ (div_pos ht (by positivity))]
    push_cast
    simpa only [mul_div_cancel₀ _ (by positivity : (2:ℝ)^v ≠ 0)] using min_le_left t (S ω)))⟩

theorem before_crossingIndex {Ω : Type*} (S : Ω → ℝ) {t : ℝ} (ht : 0 < t) (v j : ℕ)
    (ω : Ω) : j < (crossingIndex S t ht v ω).val ↔ (j:ℝ)*(t/2^v) < min t (S ω) := by
  change j+1 ≤ ⌈min t (S ω)/(t/2^v)⌉₊ ↔ _
  rw [Nat.add_one_le_ceil_iff,lt_div_iff₀ (div_pos ht (by positivity))]

theorem rounded_crossing_limit {Ω : Type*} (S : Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (ω : Ω) (hS : 0 ≤ S ω) :
    Tendsto (fun v => ((crossingIndex S t ht v ω).val:ℝ)*(t/(2:ℝ)^v)) atTop (𝓝 (min t (S ω))) := by
  let u := min t (S ω)
  have hu : 0 ≤ u := le_min ht.le hS
  have hstep : Tendsto (fun v : ℕ => t/(2:ℝ)^v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun v : ℕ => u+t/2^v) atTop (𝓝 u) by simpa using tendsto_const_nhds.add hstep)
  · intro v
    exact (div_le_iff₀ (div_pos ht (by positivity))).mp (Nat.le_ceil (u/(t/(2:ℝ)^v)))
  · intro v
    let b := t/(2:ℝ)^v
    have hb : 0 < b := div_pos ht (by positivity)
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hu hb.le)).le hb.le
    change (⌈u/b⌉₊:ℝ)*b ≤ u+b
    simpa only [add_mul,one_mul,div_mul_cancel₀ _ hb.ne'] using h

theorem sum_before_index {E : Type*} [AddCommMonoid E] (f : ℕ → E) {k l : ℕ} (h : k ≤ l) :
    ∑ j ∈ range l, (if j < k then f j else 0) = ∑ j ∈ range k, f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,Finset.mem_range]
  omega

/-- The coarse decision to include a fine step can be made with the
information at the fine left endpoint, even for an incomplete filtration. -/
theorem Coupling.observable_rounded_step {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (a : ℝ) (v n j : ℕ) (hj : j < 2^(n+v)) :
    let h := t/(2:ℝ)^(n+v)
    let S := firstCrossing sys.particle sys.reference T a
    ∃ B : Set Ω, MeasurableSet[sys.filtration ((j:ℝ)*h)] B ∧
      ∀ᵐ ω ∂P, (ω ∈ B ↔ j < 2^n*(crossingIndex S t ht v ω).val) := by
  intro h S
  let m := 2^n
  let H := t/(2:ℝ)^v
  have hm : 0 < m := pow_pos (by decide) _
  have hh : 0 < h := div_pos ht (by positivity)
  have hco : (m:ℝ)*h = H := by dsimp [m,h,H]; push_cast; rw [pow_add]; field_simp
  let r := ((j/m:ℕ):ℝ)*H
  have hle : r ≤ (j:ℝ)*h := by
    dsimp only [r]; rw [← hco, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self j m) hh.le
  have hlt : (j:ℝ)*h < t := by
    dsimp [h]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hj' : (j:ℝ) < (2:ℝ)^(n+v) := by exact_mod_cast hj
    nlinarith [mul_lt_mul_of_pos_right hj' ht]
  have hr₀ : 0 ≤ r := by dsimp [r,H]; positivity
  have hr := hle.trans_lt hlt
  obtain ⟨B,hB,he⟩ := sys.observable_before_crossing hr₀ (hr.trans_le htT) a
  refine ⟨B,sys.filtration.mono hle _ hB,sys.continuous_paths.mono fun ω hw => ?_⟩
  rw [he ω hw,Nat.mul_comm (2^n),← Nat.div_lt_iff_lt_mul hm,before_crossingIndex S ht,lt_min_iff]
  exact (and_iff_right hr).symm

end SignalDiffusion
