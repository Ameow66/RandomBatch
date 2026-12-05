module

public import SignalDiffusion.Statement

@[expose] public section
namespace SignalDiffusion

/-- Choose the smoothing exponent first, then the accuracy exponent. Positivity
of both parameters is explicit in the trajectory theorems. -/
def SequentialRateWindow (d : ℕ) (ρ β α : ℝ) : Prop :=
  if d ≤ 3 then β < ρ/2 ∧ α < ρ/2
  else β < ρ/((d:ℝ)-1) ∧
    (if β ≤ ρ/(d:ℝ) then α < (ρ-((d:ℝ)-4)*β)/2
     else α < ρ-((d:ℝ)-2)*β)

theorem sequentialRateWindow_iff {d : ℕ} (hd : 2 ≤ d) {ρ β α : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    SequentialRateWindow d ρ β α ↔ RateWindow d ρ β α := by
  by_cases small : d ≤ 3
  · rcases (show d=2 ∨ d=3 by omega) with rfl | rfl
    · simp [SequentialRateWindow,rateWindow_two hρ,and_comm]
    · simp [SequentialRateWindow,rateWindow_three,and_comm]
  have hdim : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have pd : (0:ℝ) < d := by linarith
  have pm : 0 < (d:ℝ)-1 := by linarith
  unfold SequentialRateWindow RateWindow
  rw [ite_eq_right small,max_eq_left (by linarith : 0 ≤ (d:ℝ)-4),lt_div_iff₀ pm]
  simp only [lt_min_iff,max_lt_iff]
  by_cases h : β ≤ ρ/(d:ℝ)
  · rw [ite_eq_left h]
    have split := (le_div_iff₀ pd).mp h
    constructor
    · rintro ⟨hb,ha⟩
      constructor <;> constructor <;> nlinarith
    · rintro ⟨⟨ha,_⟩,⟨_,hb⟩⟩
      exact ⟨by linarith,ha⟩
  · rw [ite_eq_right h]
    have split := (div_lt_iff₀ pd).mp (lt_of_not_ge h)
    constructor
    · rintro ⟨hb,ha⟩
      constructor <;> constructor <;> nlinarith
    · rintro ⟨_,⟨ha,hb⟩⟩
      exact ⟨by linarith,ha⟩

end SignalDiffusion
