module

public import SignalDiffusion.MeshEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Finset
namespace SignalDiffusion

/-- Refining each cell into the same number of subcells exactly preserves a
left-endpoint Brownian sum if the coefficient is held fixed on each cell. -/
theorem refine_mesh_sum (a W : ℕ → ℝ) (l m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range (l*m), a (j/m) * (W (j+1)-W j) =
      ∑ j ∈ range l, a j * (W ((j+1)*m)-W (j*m)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    trans ∑ j ∈ range m, a l * (W (l*m+(j+1))-W (l*m+j))
    · apply sum_congr rfl
      intro j hj
      have he : (l*m+j)/m = l := by
        rw [Nat.add_comm (l*m),Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt (mem_range.mp hj),Nat.zero_add]
      simp only [he,Nat.add_assoc]
    · rw [← mul_sum, sum_range_sub (fun n => W (l*m+n))]
      simp [Nat.succ_mul]

/-- Integrate a step function on a uniform grid. Values at either end of
each open cell may be chosen arbitrarily. -/
theorem integral_on_mesh {h : ℝ} (hh : 0 < h) (l : ℕ) {f : ℝ → ℝ} (v : ℕ → ℝ)
    (cells : ∀ j < l, ∀ r ∈ Ioo ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h), f r = v j) :
    IntervalIntegrable f volume 0 ((l:ℝ)*h) ∧
      (∫ r in (0:ℝ)..((l:ℝ)*h), f r) = h * ∑ j ∈ range l, v j := by
  let time (j : ℕ) := (j:ℝ)*h
  have ord (j : ℕ) : time j ≤ time (j+1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) hh.le
  have eq (j : ℕ) (hj : j < l) : (uIoo (time j) (time (j+1))).EqOn f (fun _ => v j) := by
    rw [uIoo_of_le (ord j)]
    exact fun r hr => cells j hj r hr
  have hi (j : ℕ) (hj : j < l) : IntervalIntegrable f volume (time j) (time (j+1)) :=
    (intervalIntegrable_congr_uIoo (eq j hj)).mpr intervalIntegrable_const
  have hzero : time 0 = 0 := by simp [time]
  refine ⟨hzero ▸ IntervalIntegrable.trans_iterate hi,?_⟩
  rw [← hzero, ← intervalIntegral.sum_integral_adjacent_intervals hi, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_congr_uIoo (eq j (mem_range.mp hj)),intervalIntegral.integral_const]
  dsimp only [time]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- On a common refinement, the mesh value from a coarser dyadic partition
is obtained by integer division of the fine cell index. -/
theorem dyadicLeft_on_subcell {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (n j m : ℕ) (hm : 0 < m) (hlen : (m:ℝ)*h = t/2^n)
    {r : ℝ} (hr : r ∈ Ioo ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h)) :
    dyadicLeft t n r = ((j/m:ℕ):ℝ)*((m:ℝ)*h) := by
  have hdiv : j/m*m ≤ j := Nat.div_mul_le_self j m
  have hnext : j+1 ≤ (j/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hcell : ((j/m:ℕ):ℝ)*((m:ℝ)*h) ≤ r :=
    le_trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv) hh.le) hr.1.le
  have hcell' : r < (((j/m:ℕ):ℝ)+1)*((m:ℝ)*h) :=
    lt_of_lt_of_le hr.2 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnext) hh.le)
  have hpos : (0:ℝ) < 2^n := by positivity
  have hr₀ := (mul_nonneg (Nat.cast_nonneg j) hh.le).trans hr.1.le
  have hf : ⌊(2:ℝ)^n*r/t⌋₊ = j/m := by
    apply (Nat.floor_eq_iff (div_nonneg (mul_nonneg hpos.le hr₀) ht.le)).mpr
    rw [hlen] at hcell hcell'
    constructor
    · apply (le_div_iff₀ ht).mpr
      rw [← mul_div_assoc] at hcell
      linarith [(div_le_iff₀ hpos).mp hcell]
    · apply (div_lt_iff₀ ht).mpr
      rw [← mul_div_assoc] at hcell'
      linarith [(lt_div_iff₀ hpos).mp hcell']
  rw [dyadicLeft,hf,hlen]
  ring

end SignalDiffusion
