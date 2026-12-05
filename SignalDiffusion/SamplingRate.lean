module

public import SignalDiffusion.Sampling
public import SignalDiffusion.Statement
public import RBMProof.BlockIteration

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
namespace SignalDiffusion

open RBMProof (Space)

/-- The strict window leaves room for both signal Bernstein margins and
for concentration of the slope row, whose maximum grows as N^((d-1)β). -/
theorem sampling_exponents {d : ℕ} {ρ β α : ℝ} (h : RateWindow d ρ β α) :
    ∃ θ : ℝ, max α β < θ ∧ max ((d:ℝ)-4) 0 * β + 2*θ < ρ ∧
      ((d:ℝ)-2)*β + θ < ρ ∧ ((d:ℝ)-1)*β < ρ := by
  obtain ⟨θ,hlo,hhi⟩ := exists_between h
  obtain ⟨hv,hb⟩ := lt_min_iff.mp hhi
  have hg := (le_max_right α β).trans_lt hlo
  exact ⟨θ,hlo,by linarith,by linarith,by linarith⟩

/-- Convert B ≤ B₀ Nᵇ log(eN), V ≤ V₀ Nᵛ log(eN) into an algebraic
fixed-time deviation with arbitrary polynomial failure probability. N₀ is
chosen before the partition, time, coupled solution and observable. -/
theorem sampling_rate {ρ b v θ γ c B₀ V₀ : ℝ} (h₁ : v+2*θ < ρ) (h₂ : b+θ < ρ)
    (hγ : 0 < γ) (hc : 0 < c) (hB : 0 < B₀) (hV : 0 < V₀) :
    ∀ᶠ N : ℕ in atTop, ∀ {d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
      {response : ℝ → ℝ}
      (S : Coupling d N p Ω P u₀ K τ T response) (_ : 2 ≤ p) (_ : p ≤ N)
      (_ : c*(N:ℝ)^ρ ≤ ((p-1 : ℕ) : ℝ)) {t : ℝ} (_ : t ∈ Icc 0 T)
      (f : Space d → ℝ) (_ : Measurable f),
      let l := log (exp 1*(N:ℝ))
      (∀ z, |f z| ≤ B₀*l*(N:ℝ)^b) →
      (∀ a, (∫ y, (f (a-y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V₀*l*(N:ℝ)^v) →
      P.real {ω | ∃ i, (N:ℝ)^(-θ) ≤ |batchSignal S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f
        (S.reference t ω) i - meanSignal f (S.density t) (S.reference t ω i)|} ≤
        2*(N:ℝ)^(-γ) := by
  have one (A q z : ℝ) (hA : 0 < A) (hq : q+z < ρ) :
      ∀ᶠ N : ℕ in atTop, A*(log (exp 1*(N:ℝ)))^2 * (N:ℝ)^q ≤ c*(N:ℝ)^ρ * (N:ℝ)^(-z) := by
    have h := RBMProof.eventual_polylog_threshold (a := -(ρ-z)) (q := -q)
      (by linarith) 2 (A/c) (div_pos hA hc)
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N h hN
    have hpos : (0:ℝ) < N := by exact_mod_cast hN
    rw [neg_neg,neg_neg,rpow_two] at h
    rw [mul_assoc c,← rpow_add hpos,← div_le_iff₀' hc]
    convert h.le using 1; ring
  have hv := one (16*V₀*(1+γ)) v (2*θ) (by positivity) h₁
  have hb := one (4*B₀*(1+γ)) b θ (by positivity) h₂
  filter_upwards [hv,hb,eventually_gt_atTop (1:ℕ)] with N hvN hbN hN
  intro d p Ω _ P _ u₀ K τ T response S hp hpN hn t ht f hf _ hbf hvf
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  let l := log (exp 1*(N:ℝ))
  have hl : l = 1+log (N:ℝ) := by dsimp [l]; rw [log_mul (exp_pos _).ne' hpos.ne', log_exp]
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hl' : 0 < l := by linarith
  apply sampling_polynomial S hp hpN ht f hf hγ (h := (N:ℝ)^(-θ)) (B := B₀*l*(N:ℝ)^b) (V := V₀*l*(N:ℝ)^v)
    (by positivity) (by positivity) (by positivity) hbf hvf
  · have he : ((N:ℝ)^(-θ))^2 = (N:ℝ)^(-(2*θ)) := by
      rw [← rpow_natCast _ 2, ← rpow_mul hpos.le]; congr 1; push_cast; ring
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (rpow_nonneg hpos.le _))
    apply le_trans _ hvN
    change 16*(V₀*l*(N:ℝ)^v)*((1+γ)*log (N:ℝ)) ≤ 16*V₀*(1+γ)*l^2*(N:ℝ)^v
    have := mul_le_mul_of_nonneg_left (show log (N:ℝ) ≤ l by linarith)
      (show 0 ≤ 16*(V₀*l*(N:ℝ)^v)*(1+γ) by positivity)
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_right hn (rpow_nonneg hpos.le _))
    apply le_trans _ hbN
    change 4*(B₀*l*(N:ℝ)^b)*((1+γ)*log (N:ℝ)) ≤ 4*B₀*(1+γ)*l^2*(N:ℝ)^b
    have := mul_le_mul_of_nonneg_left (show log (N:ℝ) ≤ l by linarith)
      (show 0 ≤ 4*(B₀*l*(N:ℝ)^b)*(1+γ) by positivity)
    linarith

end SignalDiffusion
