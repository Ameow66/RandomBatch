module

public import SignalDiffusion.PrefixMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space)

/-- Rounding the stopping time up on a coarse grid includes at most one
additional coarse cell, regardless of the number of fine cells in it. -/
theorem crossing_index_overshoot {Ω : Type*} (S : Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (ω : Ω) (hS : 0 ≤ S ω) (n v : ℕ) :
    2^n*(crossingIndex S t ht v ω).val ≤ (crossingIndex S t ht (n+v) ω).val + 2^n := by
  let u := min t (S ω)
  let H := t/(2:ℝ)^v
  let h := t/(2:ℝ)^(n+v)
  have hH : 0 < H := div_pos ht (by positivity)
  have hh : 0 < h := div_pos ht (by positivity)
  have hco : (2:ℝ)^n*h = H := by dsimp [h,H]; rw [pow_add]; field_simp
  have hf := (div_le_iff₀ hh).mp (Nat.le_ceil (u/h))
  have hc := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (le_min ht.le hS) hH.le)).le hH.le
  rw [add_mul,div_mul_cancel₀ _ hH.ne',one_mul] at hc
  have hcast : ((2:ℝ)^n*(⌈u/H⌉₊:ℝ))*h ≤ ((⌈u/h⌉₊:ℝ)+2^n)*h := by
    rw [add_mul,mul_right_comm,hco,mul_comm H]
    linarith
  have := le_of_mul_le_mul_right hcast hh
  change 2^n*⌈u/H⌉₊ ≤ ⌈u/h⌉₊+2^n
  exact_mod_cast this

theorem prefix_overshoot_bound (f : ℕ → ℝ) {D : ℝ} (m k l s : ℕ)
    (hkl : k ≤ l) (hsl : s ≤ l) (hsk : s ≤ k+m)
    (hpos : ∀ j < l, 0 ≤ f j) (hD : 0 ≤ D) (hbound : ∀ j < l, f j ≤ D) :
    ∑ j ∈ range s, f j ≤ (∑ j ∈ range k, f j) + (m:ℝ)*D := by
  by_cases hs : s ≤ k
  · have hle : (∑ j ∈ range s, f j) ≤ ∑ j ∈ range k, f j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun j hj _ => hpos _ ((Finset.mem_range.mp hj).trans_le hkl))
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hD))
  · have he : s = k+(s-k) := by omega
    calc
      _ = (∑ j ∈ range k, f j) + ∑ j ∈ range (s-k), f (k+j) := by conv_lhs => rw [he,sum_range_add]
      _ ≤ (∑ j ∈ range k, f j) + ∑ _j ∈ range (s-k), D := by
        apply add_le_add_right
        exact sum_le_sum fun j hj => hbound _ (by have := Finset.mem_range.mp hj; omega)
      _ ≤ _ := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s-k ≤ m by omega)) hD

/-- Integrability of a coefficient retained by a past-measurable version of
a decision, even if the hitting time itself uses a null-set completion. -/
theorem masked_power_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a D : Ω → ℝ} {B : Set Ω} (hB : MeasurableSet B) (ha : Measurable a)
    (Q : Ω → Prop) [DecidablePred Q] (he : ∀ᵐ ω ∂P, ω ∈ B ↔ Q ω)
    (q : ℕ) (hD : Integrable D P) (hbound : ∀ᵐ ω ∂P, |a ω|^q ≤ D ω) :
    Integrable (fun ω => if Q ω then |a ω|^q else 0) P := by
  have hme : Measurable (fun ω => |a ω|^q) := (continuous_abs.measurable.comp ha).pow_const _
  have hi := hD.mono' hme.aestronglyMeasurable (hbound.mono fun ω hw => by simpa [Real.norm_eq_abs] using hw)
  apply (hi.indicator hB).congr
  filter_upwards [he] with ω hw
  by_cases hz : Q ω <;> simp [hw,hz]

theorem expected_prefix_overshoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (l m : ℕ) {f : ℕ → Ω → ℝ} {D : Ω → ℝ} {J U : Ω → ℕ}
    (hJ : ∀ ω, J ω ≤ l) (hU : ∀ ω, U ω ≤ l) (hJU : ∀ ω, J ω ≤ U ω + m)
    (hD : Integrable D P) (hD₀ : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hpos : ∀ j < l, ∀ ω, 0 ≤ f j ω) (hb : ∀ᵐ ω ∂P, ∀ j < l, f j ω ≤ D ω)
    (hiJ : ∀ j < l, Integrable (fun ω => if j < J ω then f j ω else 0) P)
    (hiU : ∀ j < l, Integrable (fun ω => if j < U ω then f j ω else 0) P) :
    (∑ j ∈ range l, ∫ ω, (if j < J ω then f j ω else 0) ∂P) ≤
      (∑ j ∈ range l, ∫ ω, (if j < U ω then f j ω else 0) ∂P) + (m:ℝ)*(∫ ω, D ω ∂P) := by
  have hi {A : Ω → ℕ} (hm : ∀ j < l, Integrable (fun ω => if j < A ω then f j ω else 0) P) :
      Integrable (fun ω => ∑ j ∈ range l, if j < A ω then f j ω else 0) P :=
    integrable_finsetSum _ fun j hj => hm _ (Finset.mem_range.mp hj)
  rw [← integral_finsetSum _ (fun j hj => hiJ j (Finset.mem_range.mp hj)),
    ← integral_finsetSum _ (fun j hj => hiU j (Finset.mem_range.mp hj)),
    ← integral_const_mul,← integral_add (hi hiU) (hD.const_mul _)]
  apply integral_mono_ae (hi hiJ) ((hi hiU).add (hD.const_mul _))
  filter_upwards [hD₀,hb] with ω h₀ hw
  dsimp only [Pi.add_apply]
  rw [sum_before_index _ (hJ ω),sum_before_index _ (hU ω)]
  exact prefix_overshoot_bound (f := fun j => f j ω) m (U ω) l (J ω) (hU ω) (hJ ω) (hJU ω)
    (fun j hj => hpos j hj ω) h₀ hw

end SignalDiffusion
