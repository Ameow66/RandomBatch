module

public import SignalDiffusion.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace SignalDiffusion

/-- Subtraction of limits in probability, without assumptions on independence. -/
theorem sub_in_probability {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {f g : ℕ → Ω → E} {u v : Ω → E}
    (hf : TendstoInMeasure P f atTop u) (hg : TendstoInMeasure P g atTop v) :
    TendstoInMeasure P (fun k ω => f k ω - g k ω) atTop (fun ω => u ω - v ω) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have hh := (tendstoInMeasure_iff_norm.mp hf (ε/2) (half_pos hε)).add
    (tendstoInMeasure_iff_norm.mp hg (ε/2) (half_pos hε))
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
  intro k
  apply le_trans _ (measure_union_le {ω | ε/2 ≤ ‖f k ω-u ω‖} {ω | ε/2 ≤ ‖g k ω-v ω‖})
  apply measure_mono
  intro ω hω
  by_contra hn
  change ¬ (ε/2 ≤ ‖f k ω-u ω‖ ∨ ε/2 ≤ ‖g k ω-v ω‖) at hn
  push Not at hn
  change ε ≤ ‖(f k ω-g k ω)-(u ω-v ω)‖ at hω
  rw [sub_sub_sub_comm] at hω
  linarith [norm_sub_le (f k ω-u ω) (g k ω-v ω)]

theorem itoSum_sub {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℝ → Ω → E) (a b : ℝ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) :
    itoSum W (fun r z => a r z-b r z) t k ω = itoSum W a t k ω - itoSum W b t k ω := by
  simp only [itoSum, sub_smul, Finset.sum_sub_distrib]

/-- Subtracting the two coupled SDEs gives an Itô integral with the actual
amplitude difference and the same Brownian path. -/
theorem synchronous_difference {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {T : ℝ} {a b : ℝ → Ω → ℝ}
    {X Y W : ℝ → Ω → E} {ξ : Ω → E}
    (hX : SolvesIto P T W a X ξ) (hY : SolvesIto P T W b Y ξ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TendstoInMeasure P (itoSum W (fun r z => a r z - b r z) t) atTop (fun ω => X t ω - Y t ω) := by
  have h := sub_in_probability (hX.sums t ht) (hY.sums t ht)
  simpa only [← itoSum_sub, sub_sub_sub_cancel_right] using h

end SignalDiffusion
