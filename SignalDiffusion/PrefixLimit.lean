module

public import SignalDiffusion.DyadicEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

theorem probability_limit_of_pair {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {P : Measure Ω} {Y : ℕ → Ω → E} {X : Ω → E} {f : ℕ → Ω → F} {u : Ω → F}
    {g : ℕ → Ω → G} {v : Ω → G} {C : ℝ} (hC : 0 < C)
    (hf : TendstoInMeasure P f atTop u) (hg : TendstoInMeasure P g atTop v)
    (h : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω-X ω‖ ≤ C*(‖f n ω-u ω‖+‖g n ω-v ω‖)) :
    TendstoInMeasure P Y atTop X := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  let δ := ε/(2*C)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hlim := (tendstoInMeasure_iff_norm.mp hf δ hδ).add (tendstoInMeasure_iff_norm.mp hg δ hδ)
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro n
  apply le_trans _ (measure_union_le {ω | δ ≤ ‖f n ω-u ω‖} {ω | δ ≤ ‖g n ω-v ω‖})
  apply measure_mono_ae
  filter_upwards [h n] with ω hw
  intro hω
  change δ ≤ _ ∨ δ ≤ _
  by_contra! hno
  have hsum := mul_lt_mul_of_pos_left (add_lt_add hno.1 hno.2) hC
  have he : C*(δ+δ) = ε := by dsimp [δ]; field_simp; ring
  rw [he] at hsum
  exact (not_lt_of_ge (show ε ≤ ‖Y n ω-X ω‖ from hω)) (hw.trans_lt hsum)

/-- At a dyadic fraction of a fixed horizon, the prefix of the full-horizon
mesh converges to the value of the given SDE at that fraction. The definition
of a solution only supplies sums on the mesh of each endpoint separately. -/
theorem Coupling.prefix_ito_limit {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d)
    {a : ℝ → Ω → ℝ} {X : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (sol : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (pos : ∀ r ∈ Icc 0 T, ∀ ω, 0 ≤ a r ω)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (a r))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (v k : ℕ) (hk : 0 < k) (hkv : k ≤ 2^v) :
    let s := (k:ℝ)*(t/2^v)
    let h (n : ℕ) := t/(2:ℝ)^(n+v)
    let W := sys.driver.noise i c
    TendstoInMeasure P (fun n ω => ∑ j ∈ range (2^n*k), a ((j:ℝ)*h n) ω *
      (W (((j+1:ℕ):ℝ)*h n).toNNReal ω-W ((j:ℝ)*h n).toNNReal ω))
      atTop (fun ω => (X s ω-ξ ω) c) := by
  intro s h W
  let l (n : ℕ) := 2^n*k
  have hh (n : ℕ) : 0 < h n := div_pos ht (by positivity)
  have hks : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < s := mul_pos hks (div_pos ht (by positivity))
  have hst : s ≤ t := by
    have hkv' : (k:ℝ) ≤ (2:ℝ)^v := by exact_mod_cast hkv
    dsimp [s]; rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hkv' ht.le])
  have hco (n : ℕ) : (k:ℝ)*h n = s/(2:ℝ)^n := by dsimp [h,s]; rw [pow_add]; ring
  have hlen (n : ℕ) : ((l n):ℝ)*h n = s := by
    dsimp [l]; push_cast; rw [mul_assoc,hco]; field_simp
  let b (n j : ℕ) (ω : Ω) := a ((j:ℝ)*h n) ω-a (((j/k:ℕ):ℝ)*((k:ℝ)*h n)) ω
  let E (r : ℝ) (n : ℕ) (ω : Ω) := ∫ u in Ioc 0 r, (a (dyadicLeft r n u) ω-a u ω)^2
  have e0 (r : ℝ) (hr : r ∈ Icc 0 T) : TendstoInMeasure P (E r) atTop (fun _ => 0) := sol.mesh_energy r hr
  have hf := (e0 t ⟨ht.le,htT⟩).comp (tendsto_add_atTop_nat v)
  have hg := e0 s ⟨hs.le,hst.trans htT⟩
  have energy : TendstoInMeasure P (fun n ω => h n*∑ j ∈ range (l n), (b n j ω)^2) atTop (fun _ => 0) := by
    apply probability_limit_of_pair (C := 2) (by norm_num) hf hg
    intro n
    filter_upwards [sol.square_integrable] with ω hint
    have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioc 0 T) :=
      Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl
    have hnn := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
      (fun r hr => pos r ⟨hr.1.le,hr.2.trans htT⟩ ω)
    have hp := memLp_of_integrable_square_nonneg hnn (Integrable.mono_measure hint hμ)
    have he := common_mesh_discrepancy ht hs hst (hh n) (n+v) n (l n) 1 k (by decide)
      hk (hlen n) (by simp [h]) (hco n) (fun r => a r ω) hp
    have nonneg : 0 ≤ h n*∑ j ∈ range (l n), (b n j ω)^2 := mul_nonneg (hh n).le (sum_nonneg fun j _ => sq_nonneg _)
    simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg nonneg]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (by norm_num : (0:ℝ) ≤ 2))
    simpa only [Nat.div_one,Nat.cast_one,one_mul,b,E,Function.comp_apply] using he
  have hbm (n j : ℕ) (hj : j < l n) :
      Measurable[sys.filtration ((j:ℝ)*h n)] (b n j) := by
    have hjt : (j:ℝ)*h n ≤ T := calc
      _ ≤ (l n:ℝ)*h n := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (hh n).le
      _ ≤ T := (hlen n) ▸ hst.trans htT
    have hle : ((j/k:ℕ):ℝ)*((k:ℝ)*h n) ≤ (j:ℝ)*h n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self j k) (hh n).le
    exact (hm _ ⟨mul_nonneg (Nat.cast_nonneg _) (hh n).le,hjt⟩).sub ((hm _ ⟨by positivity,hle.trans hjt⟩).mono
      (sys.filtration.mono hle) le_rfl)
  have grow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp (tendsto_add_atTop_nat v)
  have hz := sys.mesh_energy_tendsto i c b (by
    filter_upwards [grow.eventually_ge_atTop t] with n hn
    exact ⟨hh n,(div_le_one (by positivity)).mpr hn,(hlen n) ▸ hst.trans htT⟩) hbm energy
  apply probability_limit_of_pair zero_lt_one hz (sol.sums s ⟨hs.le,hst.trans htT⟩)
  intro n
  filter_upwards with ω
  let w (j : ℕ) := W ((j:ℝ)*h n).toNNReal ω
  let A (j : ℕ) := a ((j:ℝ)*h n) ω
  let Bs (j : ℕ) := a ((j:ℝ)*((k:ℝ)*h n)) ω
  let Y := itoSum (sys.driver.brownian i) a s n ω
  have htime (j : ℕ) : s*(j:ℝ)/2^n = (j:ℝ)*((k:ℝ)*h n) := by rw [hco]; ring
  have he (j : ℕ) : ((j*k:ℕ):ℝ)*h n = (j:ℝ)*((k:ℝ)*h n) := by push_cast; ring
  have hc : Y c = ∑ j ∈ range (l n), Bs (j/k)*(w (j+1)-w j) := by
    rw [refine_mesh_sum Bs w (2^n) k hk]
    change (EuclideanSpace.proj c : Space d →L[ℝ] ℝ) (itoSum _ _ _ _ _) = _
    simp only [itoSum,htime,map_sum,map_smul,map_sub,smul_eq_mul,w,he]
    rfl
  let V := X s ω-ξ ω
  have hd : (∑ j ∈ range (l n), A j*(w (j+1)-w j))-V c =
      (∑ j ∈ range (l n), b n j ω*(w (j+1)-w j)) + (Y c-V c) := by
    simp only [b,sub_mul,sum_sub_distrib,hc,A,Bs]
    ring
  change ‖(∑ j ∈ range (l n), A j*(w (j+1)-w j))-V c‖ ≤
    1*(‖(∑ j ∈ range (l n), b n j ω*(w (j+1)-w j))-0‖+‖Y-V‖)
  rw [hd,one_mul,sub_zero]
  exact (norm_add_le ..).trans (add_le_add_right (PiLp.norm_apply_le (Y-V) c) _)

end SignalDiffusion
