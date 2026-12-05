module

public import SignalDiffusion.GaussianStep
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace SignalDiffusion

private theorem scaled_standard (h : ℝ≥0) :
    HasLaw (fun z : ℝ => Real.sqrt h * z) (gaussianReal 0 h) (gaussianReal 0 1) := by
  have he : (⟨(Real.sqrt (h:ℝ))^2,sq_nonneg _⟩ : ℝ≥0) = h :=
    NNReal.eq (Real.sq_sqrt h.coe_nonneg)
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  exact congrArg (gaussianReal 0) he

private theorem gaussian_cell (k : ℕ) {h : ℝ≥0} (hh : h ≤ 1) (u v : ℝ) :
    (∫ z, (u+v*z)^(k+2) ∂gaussianReal 0 h) ≤
      u^(k+2) + (h:ℝ) * (|u|^(k+2)+|v|^(k+2)) * gaussianMomentConstant k := by
  have he := (scaled_standard h).integral_comp (f := fun z : ℝ => (u+v*z)^(k+2)) (by fun_prop)
  rw [← he]
  have hs : Real.sqrt (h:ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hh)
  simpa only [Function.comp_def, mul_assoc,Real.sq_sqrt h.coe_nonneg] using
    gaussian_step_moment k u v (Real.sqrt h) (Real.sqrt_nonneg _) hs

/-- One predictable Gaussian increment. Dependence between U (the running
sum) and V (the new integrand) is arbitrary. Only the new increment must
be independent of their joint past. -/
theorem gaussian_update {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (k : ℕ) (even : Even (k+2)) {h : ℝ≥0} (hh : h ≤ 1) {U V G : Ω → ℝ}
    (hm : AEMeasurable (fun ω => (U ω,V ω)) P)
    (hG : HasLaw G (gaussianReal 0 h) P)
    (hi : IndepFun (fun ω => (U ω,V ω)) G P)
    (hU : Integrable (fun ω => |U ω|^(k+2)) P) (hV : Integrable (fun ω => |V ω|^(k+2)) P) :
    Integrable (fun ω => |U ω+V ω*G ω|^(k+2)) P ∧
      (∫ ω, |U ω+V ω*G ω|^(k+2) ∂P) ≤ (∫ ω, |U ω|^(k+2) ∂P) +
        (h:ℝ) * ((∫ ω, |U ω|^(k+2) ∂P)+(∫ ω, |V ω|^(k+2) ∂P)) * gaussianMomentConstant k := by
  let Y := fun ω => (U ω,V ω)
  let μ := P.map Y
  let ν := gaussianReal 0 h
  let f (z : (ℝ × ℝ) × ℝ) := |z.1.1 + z.1.2*z.2|^(k+2)
  let bound (y : ℝ × ℝ) := |y.1|^(k+2) + (h:ℝ)*(|y.1|^(k+2)+|y.2|^(k+2))*gaussianMomentConstant k
  have hf : Measurable f := by unfold f; fun_prop
  have hY : HasLaw Y μ P := hasLaw_map hm
  let _ : IsProbabilityMeasure μ := hY.isProbabilityMeasure_iff.mp inferInstance
  have law := hi.hasLaw_prod hY hG
  have hu : Integrable (fun y : ℝ × ℝ => |y.1|^(k+2)) μ :=
    (integrable_map_measure (by fun_prop) hm).mpr hU
  have hv : Integrable (fun y : ℝ × ℝ => |y.2|^(k+2)) μ :=
    (integrable_map_measure (by fun_prop) hm).mpr hV
  have hb : Integrable bound μ := hu.add (((hu.add hv).const_mul h).mul_const _)
  have hpoint (y : ℝ × ℝ) : (∫ z, f (y,z) ∂ν) ≤ bound y := by
    simpa only [f,bound,even.pow_abs] using gaussian_cell k hh y.1 y.2
  have hpos (y : ℝ × ℝ) (z : ℝ) : 0 ≤ f (y,z) := pow_nonneg (abs_nonneg _) _
  have hint : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro y
      have h := (memLp_id_gaussianReal' (μ := 0) (v := h) (k+2 : ℕ) (by simp)).const_mul y.2
      exact ((memLp_const y.1).add h).integrable_norm_pow'
    · have hnorm (y : ℝ × ℝ) (z : ℝ) : ‖f (y,z)‖ = f (y,z) := Real.norm_of_nonneg (hpos y z)
      simp_rw [hnorm]
      apply hb.mono' hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      exact ae_of_all _ fun y => (Real.norm_of_nonneg (integral_nonneg (hpos y))).le.trans (hpoint y)
  refine ⟨law.integrable_comp hint,?_⟩
  have hbP := hY.integral_comp hb.aestronglyMeasurable
  calc
    _ = ∫ z, f z ∂μ.prod ν := law.integral_comp hf.aestronglyMeasurable
    _ = _ := integral_prod f hint
    _ ≤ ∫ y, bound y ∂μ := integral_mono hint.integral_prod_left hb hpoint
    _ = ∫ ω, bound (Y ω) ∂P := hbP.symm
    _ = _ := by
      dsimp [bound,Y]
      have hadd : Integrable (fun ω => |U ω|^(k+2)+|V ω|^(k+2)) P := hU.add hV
      rw [integral_add hU ((hadd.const_mul (h:ℝ)).mul_const (gaussianMomentConstant k)),integral_mul_const,
        integral_const_mul,integral_add hU hV]

end SignalDiffusion
