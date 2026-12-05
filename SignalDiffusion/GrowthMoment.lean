module

public import SignalDiffusion.TamedLimit
public import SignalDiffusion.ClockMesh

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Polynomial moment propagation from the sampled deterministic growth
clock. This theorem establishes finiteness of the moment before making any
estimate that integrates the original coefficient over the probability law. -/
theorem Coupling.solution_growth_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (k : ℕ) (even : Even (k+2))
    {a : ℝ → Ω → ℝ} {X : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (sol : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (pos : ∀ r ∈ Icc 0 T, ∀ ω, 0 ≤ a r ω)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (a r))
    (hX : Adapted sys.filtration X)
    (init : ∀ᵐ ω ∂P, X 0 ω = ξ ω) (g : ℝ → ℝ)
    (hg : ∀ r ∈ Icc 0 T, 0 ≤ g r)
    (grow : ∀ r ∈ Icc 0 T, ∀ ω, |a r ω|^(k+2) ≤ g r*statePower (k+2) (X r ω))
    (initial : Integrable (fun ω => statePower (k+2) (X 0 ω)) P)
    {Q : ℝ} (hQ : 0 ≤ Q) (clock : ∀ t ∈ Ioc 0 T, ∀ᶠ n in atTop, meshIntegral g t n ≤ Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun ω => statePower (k+2) (X t ω)) P ∧
    (∫ ω, statePower (k+2) (X t ω) ∂P) ≤ (∫ ω, statePower (k+2) (X 0 ω) ∂P)*
      exp (gaussianMomentConstant k*(T+(d:ℝ)*meshStateFactor d (k+2)*Q)) := by
  let C := meshStateFactor d (k+2)
  let M := ∫ ω, statePower (k+2) (X 0 ω) ∂P
  have hM : 0 ≤ M := integral_nonneg fun ω => zero_le_one.trans (statePower_one_le ..)
  have hC : 0 ≤ C := by dsimp [C,meshStateFactor]; positivity
  have hc := gaussianMomentConstant_nonneg k
  by_cases hz : t=0
  · subst t
    refine ⟨initial,le_mul_of_one_le_right hM (one_le_exp ?_)⟩
    exact mul_nonneg hc (add_nonneg ht.2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hQ))
  have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  let h (n : ℕ) := t/(2:ℝ)^n
  let s (n j : ℕ) := (j:ℝ)*h n
  let G (n j : ℕ) (ω : Ω) := sys.driver.brownian i (s n (j+1)) ω-sys.driver.brownian i (s n j) ω
  let Z (n : ℕ) := tameState (fun j => X (s n j)) (fun j => a (s n j)) (G n)
  have lim := sys.tamed_trajectory_limit i sol pos hm init hpos ht.2
  apply moment_of_mesh_limit (statePower (d := d) (k+2)) (statePower_continuous _) (fun x => zero_le_one.trans (statePower_one_le _ x))
    lim (mul_nonneg hM (exp_pos _).le)
  have large := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop t
  filter_upwards [clock t ⟨hpos,ht.2⟩,large] with n hn hn'
  have hh : 0 < h n := div_pos hpos (by positivity)
  have hlen : ((2^n:ℕ):ℝ)*h n=t := by dsimp [h]; push_cast; field_simp
  have hs (j : ℕ) (hj : j ≤ 2^n) : s n j ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le).trans_eq hlen).trans ht.2⟩
  have sz : s n 0=0 := by simp [s]
  have hi : Integrable (fun ω => statePower (k+2) (X (s n 0) ω)) P := sz.symm ▸ initial
  have est := sys.tame_mesh_moment i k even (2^n) hh.le ((div_le_one (by positivity)).mpr hn')
    (fun j => X (s n j)) (fun j => a (s n j)) (fun j => g (s n j))
    (fun j hj => hg _ (hs _ hj.le)) (fun j _ => hX (s n j)) (fun j hj => hm _ (hs _ hj.le))
    (fun j hj => grow _ (hs _ hj.le)) hi
  refine ⟨est.1,est.2.trans ?_⟩
  dsimp only at *
  rw [sz,hlen]
  apply mul_le_mul_of_nonneg_left _ hM
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (add_le_add ht.2 (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Nat.cast_nonneg _) hC))) hc

end SignalDiffusion
