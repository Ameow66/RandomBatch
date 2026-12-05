module

public import SignalDiffusion.Stopping
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Paths Space)

private theorem crossing_lower {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) {T a : ℝ}
    (hT : 0 ≤ T) (ω : Ω) : 0 ∈ lowerBounds (insert T (crossingTimes X Y T a ω)) := by
  intro r hr
  rcases hr with he | hr
  · simpa only [he] using hT
  · obtain ⟨i,_,ht⟩ := mem_iUnion.mp hr
    exact ht.1

theorem firstCrossing_bounds {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) {T a : ℝ}
    (hT : 0 ≤ T) (ω : Ω) : firstCrossing X Y T a ω ∈ Icc 0 T :=
  ⟨le_csInf (insert_nonempty ..) (crossing_lower X Y hT ω),
    csInf_le ⟨0,crossing_lower X Y hT ω⟩ (mem_insert ..)⟩

private theorem crossing_le_of_hit {d N : ℕ} {Ω : Type*} {X Y : Paths d N Ω}
    {r T a : ℝ} {ω : Ω} (hr : r ∈ Icc 0 T) (i : Fin N) (hi : a ≤ ‖X r ω i - Y r ω i‖) :
    firstCrossing X Y T a ω ≤ r :=
  csInf_le ⟨0,crossing_lower X Y (hr.1.trans hr.2) ω⟩ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hi,hr⟩))

/-- Every component is bounded by the threshold at all stopped times,
including on paths that touch the threshold exactly at the horizon. -/
theorem displacement_at_stop_le {d N : ℕ} {Ω : Type*} {X Y : Paths d N Ω}
    {t T a : ℝ} {ω : Ω} (ht : t ∈ Icc 0 T) (ha : 0 ≤ a)
    (hc : ∀ i, ContinuousOn (fun r => X r ω i) (Icc 0 T) ∧ ContinuousOn (fun r => Y r ω i) (Icc 0 T))
    (hinit : ∀ i, X 0 ω i = Y 0 ω i) (i : Fin N) :
    ‖X (min t (firstCrossing X Y T a ω)) ω i - Y (min t (firstCrossing X Y T a ω)) ω i‖ ≤ a := by
  let S := firstCrossing X Y T a ω
  let u := min t S
  have hS := firstCrossing_bounds (a := a) X Y (ht.1.trans ht.2) ω
  have hu : 0 ≤ u := le_min ht.1 hS.1
  have huT : u ≤ T := (min_le_left ..).trans ht.2
  let f (r : ℝ) := ‖X r ω i-Y r ω i‖
  have hzero : f 0 = 0 := by simp [f,hinit i]
  have hcont : ContinuousOn f (Icc 0 u) := ((hc i).1.sub (hc i).2).norm.mono (Icc_subset_Icc_right huT)
  change f u ≤ a
  by_contra! h
  have hmem : a ∈ Icc (f 0) (f u) := ⟨hzero.symm ▸ ha,h.le⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hu hcont hmem
  have hru : r < u := lt_of_le_of_ne hr.2 (fun eq => by rw [eq] at he; linarith)
  have hSr := crossing_le_of_hit (X := X) (Y := Y) (ω := ω) ⟨hr.1,hr.2.trans huT⟩ i he.ge
  exact (not_lt_of_ge hSr) (hru.trans_le (min_le_right ..))

/-- Before the horizon, the stopping indicator has a version measured in the
particle filtration. Its pathwise identification holds on the same continuous
paths for every deterministic observation time. -/
theorem Coupling.observable_before_crossing {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    {r : ℝ} (hr : 0 ≤ r) (hrT : r < T) (a : ℝ) :
    ∃ B : Set Ω, MeasurableSet[sys.filtration r] B ∧ ∀ ω,
      (∀ i, ContinuousOn (fun t => sys.particle t ω i) (Icc 0 T) ∧
        ContinuousOn (fun t => sys.reference t ω i) (Icc 0 T)) →
      (ω ∈ B ↔ r < firstCrossing sys.particle sys.reference T a ω) := by
  obtain ⟨D,hD,he⟩ := sys.observable_hit hr a
  refine ⟨Dᶜ,hD.compl,fun ω hc => ?_⟩
  have he := he ω fun i => ⟨(hc i).1.mono (Icc_subset_Icc_right hrT.le),
    (hc i).2.mono (Icc_subset_Icc_right hrT.le)⟩
  change ω ∉ D ↔ _
  rw [← he, ← not_le]
  apply not_congr
  constructor
  · rintro ⟨t,ht,i,hi⟩
    exact (crossing_le_of_hit ⟨ht.1,ht.2.trans hrT.le⟩ i hi).trans ht.2
  · intro h
    have hhit : ω ∈ hit sys.particle sys.reference T a := by
      by_contra hno
      have hem : crossingTimes sys.particle sys.reference T a ω = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨i,hi,ht'⟩ := mem_iUnion.mp ht
        exact hno ⟨t,ht',i,hi⟩
      simp [firstCrossing,hem] at h
      exact hrT.not_ge h
    obtain ⟨i,hi⟩ := crossing_at_first hc hhit
    exact ⟨_,⟨(firstCrossing_bounds _ _ (hr.trans hrT.le) ω).1,h⟩,i,hi⟩

end SignalDiffusion
