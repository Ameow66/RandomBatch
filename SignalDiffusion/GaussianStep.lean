module

public import SignalDiffusion.Synchronous
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal
namespace SignalDiffusion

private theorem gaussian_abs_pow (k : ℕ) :
    Integrable (fun z : ℝ => |z|^k) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  simpa only [Real.norm_eq_abs,id_eq] using h.integrable_norm_pow'

private theorem gaussian_pow (k : ℕ) :
    Integrable (fun z : ℝ => z^k) (gaussianReal 0 1) :=
  (gaussian_abs_pow k).mono' (by fun_prop) (ae_of_all _ fun z => by simp)

def gaussianMomentConstant (k : ℕ) : ℝ :=
  ∑ l ∈ range (k+1), ((k+2).choose (l+2) : ℝ) * ∫ z : ℝ, |z|^(l+2) ∂gaussianReal 0 1

theorem gaussianMomentConstant_nonneg (k : ℕ) : 0 ≤ gaussianMomentConstant k :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => by positivity)

private theorem mixed_power (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (q l : ℕ) (hl : l ≤ q) :
    v^l * u^(q-l) ≤ u^q+v^q := by
  rcases le_total u v with h | h
  · calc
      _ ≤ v^l * v^(q-l) := by gcongr
      _ = v^q := by rw [← pow_add,Nat.add_sub_of_le hl]
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hu _)
  · calc
      _ ≤ u^l * u^(q-l) := by gcongr
      _ = u^q := by rw [← pow_add,Nat.add_sub_of_le hl]
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hv _)

/-- Conditional Gaussian update used on one Brownian mesh cell. The term
linear in the standard deviation integrates to zero. All remaining terms
cost the variance, uniformly in the number of cells. -/
theorem gaussian_step_moment (k : ℕ) (u v s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ z : ℝ, (u+v*s*z)^(k+2) ∂gaussianReal 0 1) ≤ u^(k+2) +
      s^2 * (|u|^(k+2)+|v|^(k+2)) * gaussianMomentConstant k := by
  let c (l : ℕ) := (v*s)^l * u^(k+2-l) * ((k+2).choose l : ℝ)
  have expand (z : ℝ) : (u+v*s*z)^(k+2) = ∑ l ∈ range (k+2+1), c l * z^l := by
    rw [add_comm,add_pow]
    apply sum_congr rfl
    intro l _
    dsimp [c]
    rw [mul_pow (v*s) z]
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun l _ => (gaussian_pow l).const_mul (c l))]
  simp_rw [integral_const_mul]
  rw [sum_range_succ',sum_range_succ']
  have hmean : (∫ z : ℝ, z^1 ∂gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  simp only [Nat.zero_add,hmean,mul_zero,add_zero]
  have hc : c 0 * (∫ z : ℝ, z^0 ∂gaussianReal 0 1) = u^(k+2) := by simp [c]
  rw [hc,add_comm _ (u ^ (k+2))]
  apply add_le_add_right
  rw [gaussianMomentConstant,mul_sum]
  apply sum_le_sum
  intro l hl
  have hl' : l+2 ≤ k+2 := by have := mem_range.mp hl; omega
  let J := ∫ z : ℝ, |z|^(l+2) ∂gaussianReal 0 1
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hraw : |∫ z : ℝ, z^(l+2) ∂gaussianReal 0 1| ≤ J := by
    simpa only [abs_pow] using abs_integral_le_integral_abs (μ := gaussianReal 0 1) (f := fun z : ℝ => z^(l+2))
  have hpow : s^(l+2) ≤ s^2 := by
    rw [pow_add]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs hs')
  have hmix := mixed_power |u| |v| (abs_nonneg _) (abs_nonneg _) (k+2) (l+2) hl'
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left hraw (abs_nonneg _)).trans
  dsimp only [c]
  simp only [abs_mul,abs_pow,abs_of_nonneg hs,mul_pow,Nat.abs_cast]
  calc
    _ = s^(l+2) * (|v|^(l+2)*|u|^(k+2-(l+2))) * (((k+2).choose (l+2):ℝ)*J) := by ring
    _ ≤ _ := by gcongr

end SignalDiffusion
