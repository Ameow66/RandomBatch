module

public import SignalDiffusion.Statement
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Paths)

private theorem measurable_displacement {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Y : Ω → RBMProof.Space d} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => ‖X ω - Y ω‖) := (hX.sub hY).norm

/-- On continuous paths the hitting event has a countable dense-time test.
Using strict rational sublevels retains trajectories touching the threshold
at a single irrational time. -/
theorem Coupling.observable_hit {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : RBMProof.Space d → ℝ} {τ T : ℝ} (S : Coupling d N p Ω P u₀ K τ T response)
    {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    ∃ B : Set Ω, MeasurableSet[S.filtration s] B ∧ ∀ ω,
      (∀ i, ContinuousOn (fun t => S.particle t ω i) (Icc 0 s) ∧
        ContinuousOn (fun t => S.reference t ω i) (Icc 0 s)) →
      (ω ∈ hit S.particle S.reference s a ↔ ω ∈ B) := by
  let _ : Nonempty (Icc 0 s) := ⟨⟨0,le_rfl,hs⟩⟩
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (Icc 0 s)
  let Q := {q : ℚ // (q:ℝ) < a}
  let e (i : Fin N) (t : ℝ) (ω : Ω) := ‖S.particle t ω i-S.reference t ω i‖
  have hm i t (ht : t ≤ s) : Measurable[S.filtration s] (e i t) :=
    @measurable_displacement Ω (S.filtration s) d _ _ ((S.adapted_particle i).measurable_le ht)
      ((S.adapted_reference i).measurable_le ht)
  let B := ⋃ i : Fin N, ⋂ q : Q, ⋃ j : ℕ, {ω | (q.val:ℝ) < e i (z j) ω}
  have hB : MeasurableSet[S.filtration s] B := MeasurableSet.iUnion fun i => MeasurableSet.iInter fun q =>
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hm i (z j) (z j).property.2)
  refine ⟨B,hB,fun ω hw => ?_⟩
  have hc i : ContinuousOn (fun t => e i t ω) (Icc 0 s) := ((hw i).1.sub (hw i).2).norm
  change (∃ t ∈ Icc 0 s, ∃ i, a ≤ e i t ω) ↔ ω ∈ B
  simp only [B,mem_iUnion,mem_iInter,mem_ofPred_eq]
  constructor
  · rintro ⟨t,ht,i,hi⟩
    refine ⟨i,fun q => ?_⟩
    exact hz.exists_mem_open (isOpen_lt continuous_const (hc i).domRestrict)
      ⟨⟨t,ht⟩,q.property.trans_le hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) (hc i)
    refine ⟨t,ht,i,?_⟩
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    obtain ⟨j,hj⟩ := hi ⟨q,hq'⟩
    exact (not_lt_of_ge (hmax (z j).property)) (hq.trans hj)

theorem hit_nullMeasurable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : RBMProof.Space d → ℝ} {τ T : ℝ} (S : Coupling d N p Ω P u₀ K τ T response)
    (hT : 0 ≤ T) (a : ℝ) : NullMeasurableSet (hit S.particle S.reference T a) P := by
  obtain ⟨B,hB,he⟩ := S.observable_hit hT a
  exact ⟨B,S.filtration.le _ _ hB,S.continuous_paths.mono he⟩

def crossingTimes {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) (T a : ℝ) (ω : Ω) : Set ℝ :=
  ⋃ i, (fun t => ‖X t ω i - Y t ω i‖) ⁻¹' Ici a ∩ Icc 0 T

def firstCrossing {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) (T a : ℝ) (ω : Ω) : ℝ :=
  sInf (insert T (crossingTimes X Y T a ω))

theorem crossing_at_first {d N : ℕ} {Ω : Type*} {X Y : Paths d N Ω} {T a : ℝ} {ω : Ω}
    (hc : ∀ i, ContinuousOn (fun t => X t ω i) (Icc 0 T) ∧
      ContinuousOn (fun t => Y t ω i) (Icc 0 T)) (hh : ω ∈ hit X Y T a) :
    ∃ i, a ≤ ‖X (firstCrossing X Y T a ω) ω i - Y (firstCrossing X Y T a ω) ω i‖ := by
  let times := crossingTimes X Y T a ω
  have hcomp : IsCompact times := by
    apply isCompact_iUnion
    intro i
    obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp ((hc i).1.sub (hc i).2).norm (Ici a) isClosed_Ici
    simp only [Pi.sub_apply] at he
    rw [he, inter_comm]
    exact isCompact_Icc.inter_right hu
  obtain ⟨t,ht,i,hi⟩ := hh
  have hne : times.Nonempty := ⟨t, mem_iUnion.mpr ⟨i,hi,ht⟩⟩
  have hle : sInf times ≤ T := (csInf_le hcomp.bddBelow hne.choose_spec).trans (by
    obtain ⟨_,_,h⟩ := mem_iUnion.mp hne.choose_spec
    exact h.2)
  have he : firstCrossing X Y T a ω = sInf times := by
    unfold firstCrossing
    rw [csInf_insert hcomp.bddBelow hne, inf_eq_right.mpr hle]
  rw [he]
  obtain ⟨j,hj,_⟩ := mem_iUnion.mp (hcomp.sInf_mem hne)
  exact ⟨j,hj⟩

def stoppedSum {d N : ℕ} {Ω : Type*} (X Y : Paths d N Ω) (T a : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  let t := firstCrossing X Y T a ω
  ∑ i, ‖X t ω i - Y t ω i‖^m

theorem hit_markov {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X Y : Paths d N Ω} {T a : ℝ} (ha : 0 < a) (m : ℕ)
    (hc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => X t ω i) (Icc 0 T) ∧
      ContinuousOn (fun t => Y t ω i) (Icc 0 T))
    (hInt : Integrable (stoppedSum X Y T a m) P) :
    a^m * P.real (hit X Y T a) ≤ ∫ ω, stoppedSum X Y T a m ω ∂P := by
  have hsub : hit X Y T a ≤ᵐ[P] {ω | a^m ≤ stoppedSum X Y T a m ω} := by
    filter_upwards [hc] with ω hω
    intro h
    obtain ⟨i,hi⟩ := crossing_at_first hω h
    apply (pow_le_pow_left₀ ha.le hi m).trans
    unfold stoppedSum
    exact Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg
      (X (firstCrossing X Y T a ω) ω j - Y (firstCrossing X Y T a ω) ω j)) m) (Finset.mem_univ i)
  have hm := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg ha.le _)).trans
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) hInt _)

private theorem moment_order {γ θ b : ℝ} (hbθ : b < θ) :
    ∃ m : ℕ, 2 ≤ m ∧ 1+γ < (m:ℝ)*(θ-b) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+γ)/(θ-b))
  refine ⟨n+2, by omega, ?_⟩
  have := (div_lt_iff₀ (sub_pos.mpr hbθ)).mp hn
  push_cast
  nlinarith

theorem finite_trajectory_of_moment {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : RBMProof.Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) {α b θ γ D : ℝ} (hD : 0 < D)
    (hN₁ : 1 ≤ N) (hab : α ≤ b) (m : ℕ) (hm : 1+γ < (m:ℝ)*(θ-b))
    (hInt : Integrable (stoppedSum sys.particle sys.reference T ((N:ℝ)^(-b)) m) P)
    (hbound : (∫ ω, stoppedSum sys.particle sys.reference T ((N:ℝ)^(-b)) m ω ∂P)
      ≤ D * (N:ℝ)^(1-(m:ℝ)*θ)) :
    P.real (hit sys.particle sys.reference T ((N:ℝ)^(-α))) ≤ D*(N:ℝ)^(-γ) := by
  let M : ℝ := N
  have hN : 1 ≤ M := by dsimp [M]; exact_mod_cast hN₁
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hN
  have hlev : M^(-b) ≤ M^(-α) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hmono : P.real (hit sys.particle sys.reference T (M^(-α))) ≤
      P.real (hit sys.particle sys.reference T (M^(-b))) := by
    apply measureReal_mono _ (measure_ne_top P _)
    rintro ω ⟨t,ht,i,hi⟩
    exact ⟨t,ht,i,hlev.trans hi⟩
  have hpre := (hit_markov P (Real.rpow_pos_of_pos hM (-b)) m sys.continuous_paths hInt).trans hbound
  change _ ≤ D * M^(-γ)
  apply hmono.trans
  have hf : (M^(-b))^m = M^(-(m:ℝ)*b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    congr 1
    ring
  rw [hf] at hpre
  apply le_of_mul_le_mul_left (a := M^(-(m:ℝ)*b)) _ (Real.rpow_pos_of_pos hM _)
  apply hpre.trans
  rw [mul_left_comm, ← Real.rpow_add hM]
  gcongr
  linarith

/-- Closing step of the main proof. The hypothesis is a bound on the actual
terminal stopped sum derived from the trajectories, with arbitrarily high
moments. It is an intermediate assumption, not a proof of the SDE moment estimate. -/
theorem trajectory_of_stopped_moments {d : ℕ} {u₀ K : RBMProof.Space d → ℝ}
    {j : RBMProof.Mollifier d} {ρ β T : ℝ} (S : SystemSequence d u₀ K j ρ β T)
    {α b θ : ℝ} (hab : α ≤ b) (hbθ : b < θ)
    (moment : ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop,
      letI := S.mΩ k
      let F := stoppedSum (S.system k).particle (S.system k).reference T ((S.N k : ℝ)^(-b)) m
      Integrable F (S.P k) ∧ ∫ ω, F ω ∂S.P k ≤ D * (S.N k : ℝ)^(1-(m:ℝ)*θ)) :
    TrajectoryEstimate S α := by
  intro γ hγ
  obtain ⟨m,hm,horder⟩ := moment_order (γ := γ) hbθ
  obtain ⟨D,hD,hbound⟩ := moment m hm
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound] with k hk
  let _ := S.mΩ k
  let _ := S.probability k
  have hN : 1 ≤ S.N k := by have := S.admissible k; omega
  exact finite_trajectory_of_moment (S.system k) hD hN hab m horder hk.1 hk.2

universe w

/-- Uniform closure for the paper's quantifier order, conditional on the
stopped moments of the given SDE at the stated normalization. -/
theorem uniform_of_stopped_moments {d : ℕ} {u₀ K : RBMProof.Space d → ℝ}
    {j : RBMProof.Mollifier d} {ρ β α b θ T : ℝ} (hab : α ≤ b) (hbθ : b < θ)
    (moments : ∀ c D : ℝ, 0 < c → ∀ m : ℕ, 2 ≤ m →
      ∃ H : ℝ, 0 < H ∧ ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ p → p ≤ N → p ∣ N →
      c*(N:ℝ)^ρ ≤ ((p-1 : ℕ) : ℝ) → ∀ τ : ℝ, 0 < τ →
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (sys : Coupling d N p Ω P u₀ (mollify j K ((N:ℝ)^(-β))) τ T),
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, sys.density t x ≤ D) →
      let F := stoppedSum sys.particle sys.reference T ((N:ℝ)^(-b)) m
      Integrable F P ∧ ∫ ω, F ω ∂P ≤ H * (N:ℝ)^(1-(m:ℝ)*θ)) :
    UniformTrajectory.{w} u₀ K j ρ β α T := by
  intro c D γ hc _
  obtain ⟨m,hm,horder⟩ := moment_order (γ := γ) hbθ
  obtain ⟨H,hH,N₀,hbound⟩ := moments c D hc m hm
  refine ⟨H,hH,N₀,?_⟩
  intro N p hN hp hpN hdvd hgrowth τ hτ Ω _ P _ sys hu
  obtain ⟨hi,hb⟩ := hbound N p hN hp hpN hdvd hgrowth τ hτ Ω P sys hu
  exact finite_trajectory_of_moment sys hH (by omega) hab m horder hi hb

end SignalDiffusion
