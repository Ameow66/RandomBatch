module

public import SignalDiffusion.StoppedPath

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Evaluate the actual displacement at a capped first crossing without
assuming that the original probability space or its filtration is complete. -/
theorem Coupling.stopped_displacement_measurable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : ℝ) (i : Fin N) :
    let S := firstCrossing sys.particle sys.reference T a
    AEMeasurable (fun ω => sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i) P := by
  classical
  intro S
  let Good (ω : Ω) := ∀ j, ContinuousOn (fun r => sys.particle r ω j) (Icc 0 T) ∧
    ContinuousOn (fun r => sys.reference r ω j) (Icc 0 T)
  have hgood : ∀ᵐ ω ∂P, Good ω := sys.continuous_paths
  obtain ⟨D,hsub,hD,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have cont (ω : Ω) (hω : ω ∉ D) : Good ω := Classical.byContradiction fun hn => hω (hsub hn)
  let U (ω : Ω) := if ω ∈ D then T else S ω
  have hT := ht.1.trans ht.2
  have hU ω : U ω ∈ Icc 0 T := by
    dsimp [U]
    split
    · exact ⟨hT,le_rfl⟩
    · exact firstCrossing_bounds _ _ hT ω
  have hmU : Measurable U := by
    apply measurable_of_Iic
    intro r
    by_cases hr : r < 0
    · have he : U ⁻¹' Iic r = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hw => hr.not_ge ((hU ω).1.trans hw)
      simp [he]
    by_cases hTr : T ≤ r
    · have he : U ⁻¹' Iic r = univ := eq_univ_of_forall fun ω => ((hU ω).2.trans hTr)
      simp [he]
    obtain ⟨B,hB,he⟩ := sys.observable_before_crossing (le_of_not_gt hr) (lt_of_not_ge hTr) a
    have heq : U ⁻¹' Iic r = Dᶜ ∩ Bᶜ := by
      ext ω
      by_cases hw : ω ∈ D
      · simp [U,hw,hTr]
      · have hb := he ω (cont ω hw)
        change (if ω ∈ D then T else S ω) ≤ r ↔ ω ∉ D ∧ ω ∉ B
        simp [hw,hb,S]
    exact heq ▸ hD.compl.inter (sys.filtration.le _ _ hB).compl
  let V (ω : Ω) : Icc 0 T := ⟨min t (U ω),le_min ht.1 (hU ω).1,(min_le_left ..).trans ht.2⟩
  have hV : Measurable V := (measurable_const.min hmU).subtype_mk
  let Z (r : Icc 0 T) (ω : Ω) : Space d :=
    if ω ∈ D then 0 else sys.particle r ω i-sys.reference r ω i
  have hZ : Measurable (Function.uncurry Z) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      by_cases hw : ω ∈ D
      · simpa only [Z,ite_eq_left hw] using (continuous_const : Continuous (fun _ : Icc 0 T => (0 : Space d)))
      · simp only [Z,ite_eq_right hw]
        exact (cont ω hw i).1.domRestrict.sub (cont ω hw i).2.domRestrict
    · intro r
      exact measurable_const.ite hD ((sys.adapted_particle i).measurable.sub (sys.adapted_reference i).measurable)
  apply (hZ.comp (hV.prodMk measurable_id)).aemeasurable.congr
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ D by rw [ae_iff]; simpa using hnull] with ω hw
  simp [Function.uncurry,Z,V,U,hw]

/-- Integrability of every stopped displacement moment follows from the
particle model, independently of any quantitative rate estimate. -/
theorem Coupling.stopped_moment_integrable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) {t a : ℝ} (ht : t ∈ Icc 0 T) (ha : 0 ≤ a)
    (i : Fin N) (m : ℕ) :
    let S := firstCrossing sys.particle sys.reference T a
    Integrable (fun ω => ‖sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i‖^m) P := by
  intro S
  apply (integrable_const (a^m)).mono' ((sys.stopped_displacement_measurable ht a i).norm.pow_const m).aestronglyMeasurable
  filter_upwards [sys.continuous_paths,sys.initial] with ω hc hi
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (displacement_at_stop_le ht ha hc (fun j => (hi j).1.trans (hi j).2.symm) i) _

end SignalDiffusion
