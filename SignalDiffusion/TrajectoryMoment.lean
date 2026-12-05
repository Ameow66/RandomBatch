module

public import SignalDiffusion.MomentLimit
public import SignalDiffusion.Synchronous

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped BigOperators
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Convert a deterministic-time bound on the dyadic averages of the
coefficient moments into a moment bound for two solutions driven by the
same Brownian path. No independence between the two coefficients is used. -/
theorem Coupling.synchronous_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {a b : ℝ → Ω → ℝ} {X Y : ℝ → Ω → Space d} {ξ : Ω → Space d}
    (hX : SolvesIto P T (sys.driver.brownian i) a X ξ)
    (hY : SolvesIto P T (sys.driver.brownian i) b Y ξ)
    (hm : ∀ r ∈ Icc 0 T, Measurable[sys.filtration r] (fun ω => a r ω-b r ω))
    {t Q : ℝ} (ht : t ∈ Icc 0 T) (hQ : 0 ≤ Q)
    (hint : ∀ r ∈ Icc 0 t, Integrable (fun ω => |a r ω-b r ω|^(k+2)) P)
    (hb : ∀ᶠ n : ℕ in atTop, t/(2:ℝ)^n * ∑ j ∈ range (2^n),
      ∫ ω, |a ((j:ℝ)*(t/2^n)) ω-b ((j:ℝ)*(t/2^n)) ω|^(k+2) ∂P ≤ Q) :
    Integrable (fun ω => |(X t ω - Y t ω) c|^(k+2)) P ∧
      ∫ ω, |(X t ω - Y t ω) c|^(k+2) ∂P ≤
        Real.exp (gaussianMomentConstant k*t)*gaussianMomentConstant k*Q := by
  let Δ := fun r ω => a r ω-b r ω
  let step (n j : ℕ) := (j:ℝ)*(t/2^n)
  let S := itoSum (sys.driver.brownian i) Δ t
  have hstep (n j : ℕ) (hj : j ≤ 2^n) : step n j ∈ Icc 0 t := by
    have h : (j:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hj
    have hp : (0:ℝ) < 2^n := by positivity
    dsimp [step]
    rw [← mul_div_assoc]
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1) hp.le,
      (div_le_iff₀ hp).mpr (by nlinarith [mul_le_mul_of_nonneg_right h ht.1])⟩
  have hscale (n j : ℕ) : t*(j:ℝ)/2^n = step n j := by dsimp [step]; ring
  let g (x : Space d) := |x c|^(k+2)
  have gcont : Continuous g := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.abs.pow _
  have hc := gaussianMomentConstant_nonneg k
  apply moment_of_mesh_limit (Y := S) g gcont (fun _ => pow_nonneg (abs_nonneg _) _)
    (synchronous_difference hX hY ht) (mul_nonneg (mul_nonneg (Real.exp_pos _).le hc) hQ)
  have hgrow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually_ge_atTop t
  filter_upwards [hb,hgrow] with n hn hn'
  let h := t/(2:ℝ)^n
  have hh : 0 ≤ h := div_nonneg ht.1 (by positivity)
  have hh' : h ≤ 1 := (div_le_one (by positivity)).mpr hn'
  have mesh := sys.predictable_mesh_moment i c k even (2^n) hh hh' (fun j => Δ (step n j))
    (fun j hj => hm _ ⟨(hstep n j hj.le).1,(hstep n j hj.le).2.trans ht.2⟩)
    (fun j hj => hint _ (hstep n j hj.le))
  let W := sys.driver.noise i c
  have he (ω : Ω) : g (S n ω) = |∑ j ∈ range (2^n), Δ (step n j) ω *
      (W (step n (j+1)).toNNReal ω - W (step n j).toNNReal ω)|^(k+2) := by
    change |(EuclideanSpace.proj c : Space d →L[ℝ] ℝ) (itoSum _ _ _ _ _)|^_ = _
    simp only [itoSum, hscale, map_sum, map_smul, map_sub, smul_eq_mul]
    rfl
  have hlen : ((2^n:ℕ):ℝ)*h = t := by dsimp [h]; push_cast; field_simp
  change Integrable (fun ω => g (S n ω)) P ∧ _
  simp_rw [he]
  refine ⟨mesh.1,mesh.2.trans ?_⟩
  rw [hlen]
  dsimp only [h]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hc) (Real.exp_pos _).le

end SignalDiffusion
