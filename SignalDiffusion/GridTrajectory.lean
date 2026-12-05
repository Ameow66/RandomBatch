module

public import SignalDiffusion.RandomGridLimit

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Diagonal transfer for convergence in probability. For each n one may
take an arbitrarily fine auxiliary approximation before passing n to infinity. -/
theorem probability_diagonal_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : ℕ → ℕ → Ω → ℝ} {Y X : ℕ → Ω → ℝ}
    (fine : ∀ n, TendstoInMeasure P (F n) atTop (X n))
    (coarse : ∀ v : ℕ → ℕ, TendstoInMeasure P (fun n ω => F n (v n) ω-Y n ω) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Y n ω-X n ω) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro η hη
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have chooseV (n : ℕ) : ∃ k, P.real {ω | η/2 ≤ ‖F n k ω-X n ω‖} < e n :=
    ((tendstoInMeasure_iff_measureReal_norm.mp (fine n) _ (half_pos hη)).eventually_lt_const (he n)).exists
  choose v hv using chooseV
  have hc := tendstoInMeasure_iff_measureReal_norm.mp (coarse v) _ (half_pos hη)
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := hc.add he'
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => measureReal_nonneg)
  intro n
  let B := {ω | η/2 ≤ ‖(F n (v n) ω-Y n ω)-0‖}
  let D := {ω | η/2 ≤ ‖F n (v n) ω-X n ω‖}
  apply le_trans _ ((measureReal_union_le (μ := P) B D).trans (add_le_add_right (hv n).le _))
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  by_contra h
  have h₁ : ‖(F n (v n) ω-Y n ω)-0‖ < η/2 := lt_of_not_ge (fun hh => h (Or.inl hh))
  have h₂ : ‖F n (v n) ω-X n ω‖ < η/2 := lt_of_not_ge (fun hh => h (Or.inr hh))
  have h₀ : η ≤ ‖(Y n ω-X n ω)-0‖ := hω
  simp only [sub_zero,Real.norm_eq_abs] at h₁ h₂ h₀
  rw [abs_lt] at h₁ h₂
  exact (not_lt_of_ge h₀) (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- At any random endpoint of the refining grid the numerical sum converges
to the actual solution's displacement. The choice may maximize a numerical
error over the grid, so this gives uniform control on the mesh. -/
theorem Coupling.grid_trajectory_limit {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {a : ℝ → Ω → ℝ} {X : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (sol : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (pos : ∀ r ∈ Icc 0 T, ∀ ω, 0 ≤ a r ω)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (a r))
    (init : ∀ᵐ ω ∂P, X 0 ω = ξ ω)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (pick : ∀ n : ℕ, Ω → Fin (2^n+1)) :
    let W := fun r : ℝ => sys.driver.noise i c r.toNNReal
    let h (n : ℕ) := t/(2:ℝ)^n
    TendstoInMeasure P (fun n ω => leftSum W a (h n) (pick n ω).val ω -
      (X (((pick n ω).val:ℝ)*h n) ω-ξ ω) c) atTop (fun _ => 0) := by
  intro W h
  apply probability_diagonal_transfer (F := fun n v ω => leftSum W a (h (n+v)) (2^v*(pick n ω).val) ω)
  · intro n
    apply probability_limit_finite_choice (Y := fun (j : Fin (2^n+1)) v ω => leftSum W a (h (n+v)) (2^v*j.val) ω)
      (X := fun j ω => (X ((j.val:ℝ)*h n) ω-ξ ω) c)
    intro j
    by_cases hj : j.val = 0
    · have he : (fun _ : Ω => (0:ℝ)) =ᵐ[P] (fun ω => (X ((j.val:ℝ)*h n) ω-ξ ω) c) := by
        filter_upwards [init] with ω hw
        simp [hj,hw]
      apply TendstoInMeasure.congr_right he
      intro δ hδ
      simp [hj,leftSum,hδ.not_ge]
    · simpa only [h,Nat.add_comm n,W,leftSum] using sys.prefix_ito_limit i c sol pos hm ht htT n j.val
        (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.isLt)
  · exact fun v => sys.random_grid_refinement i c sol pos hm ht htT v pick

end SignalDiffusion
