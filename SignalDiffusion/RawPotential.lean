module

public import SignalDiffusion.PowerEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
namespace SignalDiffusion
open RBMProof (Space Mollifier)

/-- Convert the power/logarithmic bounds at zero to powers with an arbitrarily
small positive slack. The strict exponent window allows this loss. -/
theorem NewtonianEnvelope.power_bounds {d : ℕ} {K : Space d → ℝ}
    (hk : NewtonianEnvelope K) {s : ℝ} (hs : 0 < s) :
    let a := (d:ℝ)-2+s
    ∃ C : ℝ, 0 < C ∧ Measurable K ∧ (∀ z, -C ≤ K z) ∧ ∀ z, z ≠ 0 →
      |K z| ≤ C*(1+‖z‖^(-a)) ∧ ‖fderiv ℝ K z‖ ≤ C*(1+‖z‖^(-(a+1))) := by
  intro a
  obtain ⟨smooth,c,hc,hl,hfar,hnear⟩ := hk
  let C := c*(1+s⁻¹)
  have hC : c ≤ C := by dsimp [C]; nlinarith [mul_nonneg hc.le (inv_pos.mpr hs).le]
  have hm : Measurable K := smooth.continuousOn.measurable_of_countable_compl (by simp)
  refine ⟨C,hc.trans_le hC,hm,fun z => (neg_le_neg hC).trans (hl z),fun z hz => ?_⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have bigger (b : ℝ) : c ≤ C*(1+r^(-b)) :=
    hC.trans (le_mul_of_one_le_right (hc.trans_le hC).le (le_add_of_nonneg_right (rpow_pos_of_pos hr _).le))
  by_cases hh : 1 ≤ r
  · exact ⟨(hfar z hh).1.trans (bigger a),(hfar z hh).2.trans (bigger (a+1))⟩
  have hr₁ := (lt_of_not_ge hh).le
  obtain ⟨hslope,hsize⟩ := hnear z hr hr₁
  have pow_bound (e f : ℝ) (hef : f ≤ e) : c*r^e ≤ C*(1+r^f) :=
    mul_le_mul hC ((rpow_le_rpow_of_exponent_ge hr hr₁ hef).trans (le_add_of_nonneg_left zero_le_one))
      (rpow_pos_of_pos hr e).le (hc.trans_le hC).le
  refine ⟨?_,hslope.trans (pow_bound _ _ (by dsimp [a]; linarith))⟩
  by_cases hdim : d = 2
  · have he : a = s := by simp [a,hdim]
    have hlog := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hr (-s))
    rw [Real.log_rpow hr] at hlog
    have hnorm : |Real.log r| ≤ s⁻¹*r^(-s) := by
      rw [abs_of_nonpos (Real.log_nonpos hr.le hr₁),← div_eq_inv_mul]
      apply (le_div_iff₀ hs).mpr
      linarith
    have hsiz : |K z| ≤ c*(1+|Real.log r|) := by simpa only [ite_eq_left hdim] using hsize
    rw [he]; apply hsiz.trans
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left hnorm hc.le,mul_nonneg hc.le (inv_pos.mpr hs).le,
      mul_nonneg hc.le (rpow_pos_of_pos hr (-s)).le]
  · have hsiz : |K z| ≤ c*r^(2-(d:ℝ)) := by simpa only [ite_eq_right hdim] using hsize
    exact hsiz.trans (pow_bound _ _ (by dsimp [a]; linarith))

/-- A ball of fixed radius captures only a bounded amount of a translated
integrable inverse power, uniformly over the location of the singularity. -/
theorem translated_power_ball {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) (had : a < d)
    (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d,
    IntegrableOn (fun z => ‖x-z‖^(-a)) (ball 0 R) ∧ ∫ z in ball 0 R, ‖x-z‖^(-a) ≤ C := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let W := (ball (0 : Space (n+1)) 1).indicator (fun z => ‖z‖^(-a))
  have hi : Integrable W := (integrable_indicator_iff measurableSet_ball).mpr
    (RBMProof.integrable_inversePower (by exact_mod_cast had) _)
  have hW z : 0 ≤ W z := indicator_nonneg (fun z _ => rpow_nonneg (norm_nonneg _) _) z
  refine ⟨volume.real (ball (0 : Space (n+1)) R)+∫ z, W z, add_nonneg measureReal_nonneg (integral_nonneg hW),?_⟩
  intro x
  let U := ball (0 : Space (n+1)) R
  have hfin : volume U ≠ ⊤ := (measure_ball_lt_top ..).ne
  have hone : IntegrableOn (fun _ : Space (n+1) => (1:ℝ)) U := integrableOn_const hfin
  have hi' := hi.comp_sub_left x
  have hdom (z : Space (n+1)) : ‖x-z‖^(-a) ≤ 1+W (x-z) := by
    by_cases h : x-z ∈ ball 0 1
    · simp [W,h]
    · have h' : 1 ≤ ‖x-z‖ := by simpa using h
      simpa only [W,indicator_of_notMem h,add_zero] using rpow_le_one_of_one_le_of_nonpos h' (neg_nonpos.mpr ha)
  have hm : Measurable (fun z : Space (n+1) => ‖x-z‖^(-a)) := by fun_prop
  have hmaj := hone.add hi'.integrableOn
  have hint := hmaj.mono' hm.aestronglyMeasurable.restrict (ae_of_all _ fun z => by
    simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg (x-z)) _)] using hdom z)
  refine ⟨hint,(integral_mono hint hmaj hdom).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hone hi'.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
  apply add_le_add_right
  exact (setIntegral_le_integral hi' (ae_of_all _ fun z => hW (x-z))).trans_eq (integral_sub_left_eq_self W volume x)

end SignalDiffusion
