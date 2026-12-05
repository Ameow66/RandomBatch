module

public import SignalDiffusion.ItoMesh
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace SignalDiffusion

private theorem eLpNorm_one_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hi : Integrable f P) (hpos : ∀ ω, 0 ≤ f ω) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)]
  exact lintegral_congr fun ω => Real.eNorm_of_nonneg (hpos ω)

/-- Fatou transfer from mesh approximations converging in probability. Both
integrability and the numerical bound are obtained for the limiting path. -/
theorem moment_of_mesh_limit {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {Y : ℕ → Ω → E} {X : Ω → E} (g : E → ℝ) (hg : Continuous g)
    (hpos : ∀ x, 0 ≤ g x)
    (conv : TendstoInMeasure P Y atTop X) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, Integrable (g ∘ Y n) P ∧ ∫ ω, g (Y n ω) ∂P ≤ C) :
    Integrable (g ∘ X) P ∧ ∫ ω, g (X ω) ∂P ≤ C := by
  obtain ⟨v,hv,hae⟩ := conv.exists_seq_tendsto_ae
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hv.tendsto_atTop.eventually hb)
  let w (n : ℕ) := v (n+L)
  have hw (n : ℕ) := hL (n+L) (Nat.le_add_left L n)
  have hme (n : ℕ) : AEStronglyMeasurable (g ∘ Y (w n)) P := (hw n).1.aestronglyMeasurable
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => g (Y (w n) ω)) atTop (𝓝 (g (X ω))) := by
    filter_upwards [hae] with ω hω
    exact hg.continuousAt.tendsto.comp (hω.comp (tendsto_add_atTop_nat L))
  have hm := aestronglyMeasurable_of_tendsto_ae atTop hme ht
  have h := Lp.eLpNorm_le_of_ae_tendsto (μ := P) (p := 1) (g := g ∘ X)
    (f := fun n => g ∘ Y (w n)) (C := ENNReal.ofReal C) (by
      filter_upwards with n
      rw [eLpNorm_one_integral (hw n).1 (fun ω => hpos _)]
      exact ENNReal.ofReal_le_ofReal (hw n).2) hme hm ht
  have hi : Integrable (g ∘ X) P :=
    memLp_one_iff_integrable.mp (h.trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_one_integral hi (fun ω => hpos _)] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp h⟩

theorem moment_of_frequent_mesh_limit {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {Y : ℕ → Ω → E} {X : Ω → E} (g : E → ℝ) (hg : Continuous g)
    (hpos : ∀ x, 0 ≤ g x) (conv : TendstoInMeasure P Y atTop X) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∃ᶠ n in atTop, Integrable (g ∘ Y n) P ∧ ∫ ω, g (Y n ω) ∂P ≤ C) :
    Integrable (g ∘ X) P ∧ ∫ ω, g (X ω) ∂P ≤ C := by
  obtain ⟨v,hv,he⟩ := extraction_of_frequently_atTop hb
  exact moment_of_mesh_limit g hg hpos (conv.comp hv.tendsto_atTop) hC (Eventually.of_forall he)

end SignalDiffusion
