module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SignalDiffusion

/-- Grönwall tested against exponential upper bounds. The observable may
come from a mesh estimate without any regularity in its time argument. -/
theorem moment_gronwall_comparison {F : ℝ → ℝ} {T A B M : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 < B)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ F t) (hbound : ∀ t ∈ Icc 0 T, F t ≤ M)
    (ineq : ∀ t ∈ Icc 0 T, ∀ S : ℝ, 0 ≤ S →
      (∀ r ∈ Icc 0 t, F r ≤ S*Real.exp (2*B*r)) →
      F t ≤ A + B * ∫ r in (0:ℝ)..t, S*Real.exp (2*B*r)) :
    ∀ t ∈ Icc 0 T, F t ≤ 2*A*Real.exp (2*B*T) := by
  let g (t : Icc 0 T) := F t / Real.exp (2*B*t)
  let S := sSup (range g)
  have hM : BddAbove (range g) := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,rfl⟩
    apply (div_le_self (hpos t t.property) (Real.one_le_exp (by have := t.property.1; positivity))).trans
    exact hbound t t.property
  have hS (r : ℝ) (hr : r ∈ Icc 0 T) : F r ≤ S*Real.exp (2*B*r) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (le_csSup hM (mem_range_self (⟨r,hr⟩ : Icc 0 T)))
  have hS₀ : 0 ≤ S := by simpa [g] using (hpos 0 ⟨le_rfl,hT⟩).trans (hS 0 ⟨le_rfl,hT⟩)
  have hcoef : 0 < 2*B := by linarith
  have hSb : S ≤ 2*A := by
    have hne : (range g).Nonempty := ⟨_,mem_range_self (⟨0,le_rfl,hT⟩ : Icc 0 T)⟩
    suffices h : S ≤ A + S/2 by linarith
    apply csSup_le hne
    rintro _ ⟨t,rfl⟩
    have hest := ineq t t.property S hS₀ (fun r hr => hS r ⟨hr.1,hr.2.trans t.property.2⟩)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp hcoef.ne',
      integral_exp,mul_zero,Real.exp_zero,smul_eq_mul] at hest
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hE : 1 ≤ Real.exp (2*B*t) := Real.one_le_exp (mul_nonneg hcoef.le t.property.1)
    have hcan : B*(S*((2*B)⁻¹*(Real.exp (2*B*t)-1))) = S/2*(Real.exp (2*B*t)-1) := by field_simp
    rw [hcan] at hest
    nlinarith only [hest,hS₀,mul_le_mul_of_nonneg_left hE hA]
  intro t ht
  exact (hS t ht).trans (mul_le_mul hSb (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hcoef.le))
    (Real.exp_pos _).le (by positivity))

theorem moment_gronwall {F : ℝ → ℝ} {T A B M : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 < B)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ F t) (hbound : ∀ t ∈ Icc 0 T, F t ≤ M)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable F volume 0 t)
    (ineq : ∀ t ∈ Icc 0 T, F t ≤ A + B * ∫ r in (0:ℝ)..t, F r) :
    ∀ t ∈ Icc 0 T, F t ≤ 2*A*Real.exp (2*B*T) := by
  apply moment_gronwall_comparison hT hA hB hpos hbound
  intro t ht S _ hs
  exact (ineq t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ht.1 (hi _ ht)
      ((show Continuous (fun r : ℝ => S*Real.exp (2*B*r)) by fun_prop).intervalIntegrable _ _) hs) hB.le) A)

end SignalDiffusion
