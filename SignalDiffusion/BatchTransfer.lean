module

public import SignalDiffusion.Model
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
noncomputable section
open scoped BigOperators
namespace SignalDiffusion
open RBMProof (Batches Space)

theorem partners_symmetric {N p : ℕ} (layout : Batches N p)
    (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    j ∈ layout.partners π i ↔ i ∈ layout.partners π j := by
  simp only [Batches.partners, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_erase,
    ne_eq, π.injective.eq_iff]
  constructor <;> rintro ⟨hne, h⟩
  · exact ⟨Ne.symm hne, by rw [layout.same_block _ _ h]; exact layout.mem_block _⟩
  · exact ⟨Ne.symm hne, by rw [layout.same_block _ _ h]; exact layout.mem_block _⟩

/-- Jensen on a row normalized by its actual sum. Using exponent m+1 also
handles a zero row without dividing by the prescribed upper bound. -/
theorem row_power {ι : Type*} [Fintype ι] (w h : ι → ℝ) (m : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) :
    (∑ i, w i * h i)^(m+1) ≤ (∑ i, w i)^m * ∑ i, w i * h i^(m+1) := by
  classical
  let R := ∑ i, w i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hw i
  rcases hR.eq_or_lt with he | hp
  · have hz : ∀ i, w i = 0 := fun i => le_antisymm
      ((Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans he.ge) (hw i)
    simp [hz]
  · have hnorm : ∑ i, w i / R = 1 := by rw [← Finset.sum_div]; exact div_self hp.ne'
    have hJ := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun i => w i / R) h
      (fun i _ => div_nonneg (hw i) hp.le) hnorm (fun i _ => hh i) (m+1)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_pow] at hJ
    have hc := (div_le_div_iff₀ (pow_pos hp (m+1)) hp).mp hJ
    rw [pow_succ R m] at hc
    change _ ≤ R^m * _
    apply le_of_mul_le_mul_right (a := R) _ hp
    linarith only [hc, mul_assoc (∑ i, w i * h i^(m+1)) (R^m) R,
      mul_comm (∑ i, w i * h i^(m+1)) (R^m)]

/-- Equation (7) of the note, before dividing both sides by the number of labels. -/
theorem symmetric_batch_power {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (h : ι → ℝ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hr : ∀ i, ∑ j, w i j ≤ C) (hh : ∀ i, 0 ≤ h i) :
    ∑ i, (∑ j, w i j * h j)^(m+1) ≤ C^(m+1) * ∑ j, h j^(m+1) := by
  calc
    _ ≤ ∑ i, C^m * ∑ j, w i j * h j^(m+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact (row_power (w i) h m (hw i) hh).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hw i j) (hr i) m)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (pow_nonneg (hh j) _)))
    _ = C^m * ∑ j, (∑ i, w j i) * h j^(m+1) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        congrArg (· * h j^(m+1)) (hs i j)
    _ ≤ C^m * ∑ j, C * h j^(m+1) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hr j) (pow_nonneg (hh j) _)) (pow_nonneg hC _)
    _ = _ := by rw [← Finset.mul_sum, pow_succ]; ring

end SignalDiffusion
