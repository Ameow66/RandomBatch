module

public import SignalDiffusion.MaximalMesh

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Refining each cell changes a predictable sum by a term controlled by
the two time-L² approximation errors. This also holds for a grid endpoint
selected after observing the whole trajectory. -/
theorem Coupling.random_grid_refinement {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {a : ℝ → Ω → ℝ} {X : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (sol : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (pos : ∀ r ∈ Icc 0 T, ∀ ω, 0 ≤ a r ω)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (a r))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (v : ℕ → ℕ) (pick : ∀ n : ℕ, Ω → Fin (2^n+1)) :
    let W := fun r : ℝ => sys.driver.noise i c r.toNNReal
    TendstoInMeasure P (fun n ω => leftSum W a (t/2^(n+v n)) (2^(v n)*(pick n ω).val) ω -
      leftSum W a (t/2^n) (pick n ω).val ω) atTop (fun _ => 0) := by
  intro W
  let m (n : ℕ) := 2^(v n)
  let l (n : ℕ) := 2^(n+v n)
  let h (n : ℕ) := t/(2:ℝ)^(n+v n)
  let H (n : ℕ) := t/(2:ℝ)^n
  let b (n j : ℕ) (ω : Ω) := a ((j:ℝ)*h n) ω - a (((j/m n:ℕ):ℝ)*H n) ω
  let J (n : ℕ) (ω : Ω) := (pick n ω).val*m n
  have hJ (n : ℕ) (ω : Ω) : J n ω ≤ l n := by
    dsimp [J,m,l]; rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (pick n ω).isLt)
  have hlen (n : ℕ) : (l n : ℝ)*h n = t := by dsimp [l,h]; push_cast; field_simp
  have hco (n : ℕ) : (m n : ℝ)*h n = H n := by dsimp [m,h,H]; push_cast; rw [pow_add]; field_simp
  have hh (n : ℕ) : 0 < h n := div_pos ht (by positivity)
  have hv : Tendsto (fun n => n+v n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n (v n)) tendsto_id
  let E (n : ℕ) (ω : Ω) := ∫ r in Ioc 0 t, (a (dyadicLeft t n r) ω-a r ω)^2
  have hE := sol.mesh_energy t ⟨ht.le,htT⟩
  have energy : TendstoInMeasure P (fun n ω => h n*∑ j ∈ range (l n), (b n j ω)^2) atTop (fun _ => 0) := by
    apply probability_limit_of_pair (by norm_num : (0:ℝ)<2) (hE.comp hv) hE
    intro n
    filter_upwards [sol.square_integrable] with ω hi
    have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioc 0 T) := Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl
    have hp := memLp_of_integrable_square_nonneg ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
      fun r hr => pos r ⟨hr.1.le,hr.2.trans htT⟩ ω) (Integrable.mono_measure hi hμ)
    have he := common_mesh_discrepancy ht ht le_rfl (hh n) (n+v n) n (l n) 1 (m n)
      (by decide) (by dsimp [m]; positivity) (hlen n) (by simp [h]) (hco n) (fun r => a r ω) hp
    simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hh n).le (sum_nonneg fun _ _ => sq_nonneg _))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (by norm_num : (0:ℝ)≤2))
    simpa only [Nat.div_one,Nat.cast_one,one_mul,b,hco,E,Function.comp_apply] using he
  have hbm (n j : ℕ) (hj : j < l n) : Measurable[sys.filtration ((j:ℝ)*h n)] (b n j) := by
    have h₁ : (j:ℝ)*h n ≤ t := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (hh n).le).trans_eq (hlen n)
    have h₂ : ((j/m n:ℕ):ℝ)*H n ≤ (j:ℝ)*h n := by
      rw [← hco,← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self j (m n)) (hh n).le
    exact (hm _ ⟨mul_nonneg (Nat.cast_nonneg _) (hh n).le,h₁.trans htT⟩).sub ((hm _ ⟨by dsimp [H]; positivity,
      h₂.trans (h₁.trans htT)⟩).mono (sys.filtration.mono h₂) le_rfl)
  have grow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).comp hv
  have lim := sys.random_prefix_energy i c b J hJ (by
    filter_upwards [grow.eventually_ge_atTop t] with n hn
    exact ⟨hh n,(div_le_one (by positivity)).mpr hn,(hlen n).le.trans htT⟩) hbm energy
  apply lim.congr_left
  intro n
  filter_upwards with ω
  let U (j : ℕ) := W ((j:ℝ)*h n) ω
  let B (j : ℕ) := a ((j:ℝ)*H n) ω
  have he (j : ℕ) : ((j*m n:ℕ):ℝ)*h n = (j:ℝ)*H n := by push_cast; rw [mul_assoc,hco]
  have eq := refine_mesh_sum B U (pick n ω).val (m n) (by dsimp [m]; positivity)
  simp only [B,U,he] at eq
  simp only [b,sub_mul,sum_sub_distrib,leftSum,J,Nat.mul_comm (2^(v n)) (pick n ω).val]
  rw [eq]

end SignalDiffusion
