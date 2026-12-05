module

public import SignalDiffusion.TamedMesh

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- In a solution of a given SDE the auxiliary growth-controlled sum and
the ordinary stochastic sum agree on the whole grid with probability
tending to one. The event is tested with the original path and raw sum. -/
theorem Coupling.tamed_trajectory_limit {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N)
    {a : ℝ → Ω → ℝ} {X : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (sol : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (pos : ∀ r ∈ Icc 0 T, ∀ ω, 0 ≤ a r ω)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (a r))
    (init : ∀ᵐ ω ∂P, X 0 ω = ξ ω) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    let s (n j : ℕ) := (j:ℝ)*(t/2^n)
    let G (n j : ℕ) (ω : Ω) := sys.driver.brownian i (s n (j+1)) ω-sys.driver.brownian i (s n j) ω
    let Z (n : ℕ) := tameState (fun j => X (s n j)) (fun j => a (s n j)) (G n)
    TendstoInMeasure P (fun n => Z n (2^n)) atTop (X t) := by
  classical
  intro s G Z
  let l (n : ℕ) := 2^n
  let R (n : ℕ) := rawState (X (s n 0)) (fun j => a (s n j)) (G n)
  let bad (n : ℕ) (c : Fin d) := {ω | ∃ j ≤ l n, 1 < |X (s n j) ω c-R n j ω c|}
  let pick (n : ℕ) (c : Fin d) (ω : Ω) : Fin (2^n+1) :=
    if h : ω ∈ bad n c then ⟨h.choose,Nat.lt_succ_of_le h.choose_spec.1⟩ else 0
  have hr (n j : ℕ) (c : Fin d) (ω : Ω) :
      R n j ω c = X 0 ω c + leftSum (fun r : ℝ => sys.driver.noise i c r.toNNReal) a (t/2^n) j ω := by
    change (EuclideanSpace.proj c : Space d →L[ℝ] ℝ) (X (s n 0) ω+∑ v ∈ range j, a (s n v) ω • G n v ω) = _
    simp only [map_add,map_sum,map_smul,G,map_sub,s,Nat.cast_zero,zero_mul,smul_eq_mul,leftSum]
    rfl
  have hbad (c : Fin d) : Tendsto (fun n => P.real (bad n c)) atTop (𝓝 0) := by
    have lim := sys.grid_trajectory_limit i c sol pos hm init ht htT (fun n => pick n c)
    have est := tendstoInMeasure_iff_measureReal_norm.mp lim 1 zero_lt_one
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds est (fun _ => measureReal_nonneg)
    intro n
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [init] with ω hw
    intro hb
    have hx : 1 < |X (s n (pick n c ω).val) ω c-R n (pick n c ω).val ω c| := by
      simpa only [pick,dite_eq_left hb] using (show ω ∈ bad n c from hb).choose_spec.2
    rw [hr,hw] at hx
    change 1 ≤ ‖(_-((X _ ω-ξ ω) c))-0‖
    simp only [sub_zero,PiLp.sub_apply,Real.norm_eq_abs]
    rw [← abs_neg (X (s n (pick n c ω).val) ω c-_)] at hx
    exact hx.le.trans_eq (congrArg abs (by ring))
  have sumBad := tendsto_finsetSum univ (fun c _ => hbad c)
  simp only [sum_const_zero] at sumBad
  have raw (n : ℕ) (ω : Ω) : R n (l n) ω = X 0 ω+itoSum (sys.driver.brownian i) a t n ω := by
    have ht' (j : ℕ) : t*(j:ℝ)/2^n=s n j := by dsimp [s]; ring
    simp only [R,l,rawState,s,Nat.cast_zero,zero_mul,itoSum,ht',G]
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro η hη
  have hlim := tendstoInMeasure_iff_measureReal_norm.mp (sol.sums t ⟨ht.le,htT⟩) η hη
  have hsum := sumBad.add hlim
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => measureReal_nonneg)
  intro n
  let B := ⋃ c, bad n c
  let D := {ω | η ≤ ‖itoSum (sys.driver.brownian i) a t n ω-(X t ω-ξ ω)‖}
  have he : P.real B ≤ ∑ c, P.real (bad n c) := measureReal_iUnion_fintype_le (μ := P) (bad n)
  apply le_trans _ ((measureReal_union_le (μ := P) B D).trans (add_le_add_left he _))
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [init] with ω hw
  intro hz
  by_cases hb : ω ∈ B
  · exact Or.inl hb
  · apply Or.inr
    have hgood (j : ℕ) (hj : j < l n) : meshNear (X (s n j) ω) (R n j ω) := by
      intro c
      exact le_of_not_gt fun h => hb (mem_iUnion.mpr ⟨c,⟨j,hj.le,h⟩⟩)
    have eq := tameState_eq_raw (fun j => X (s n j)) (fun j => a (s n j)) (G n) (l n) ω hgood
    have hdist : Z n (l n) ω-X t ω=itoSum (sys.driver.brownian i) a t n ω-(X t ω-ξ ω) := by
      change tameState _ _ _ _ _ - _ = _
      rw [eq,← show R n (l n) ω = rawState _ _ _ _ _ from rfl,raw,hw]; abel
    change η ≤ ‖itoSum (sys.driver.brownian i) a t n ω-(X t ω-ξ ω)‖
    rw [← hdist]; exact hz

end SignalDiffusion
