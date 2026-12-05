module

public import SignalDiffusion.GrowthMoment

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space Mollifier densityLaw)

theorem densityLaw_integrable_iff {d : ℕ} {u : Space d → ℝ} (hm : Measurable u)
    (hu : ∀ y, 0 ≤ u y) (f : Space d → ℝ) :
    Integrable f (densityLaw u) ↔ Integrable (fun y => f y*u y) := by
  simpa only [densityLaw,ENNReal.toReal_ofReal (hu _)] using
    integrable_withDensity_iff (μ := (volume : Measure (Space d))) (g := f) hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)

theorem densityLaw_moment_eq {d : ℕ} {u : Space d → ℝ} (hm : Measurable u)
    (hu : ∀ y, 0 ≤ u y) (f : Space d → ℝ) : ∫ y, f y ∂densityLaw u = ∫ y, f y*u y := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu _),smul_eq_mul,mul_comm (u _) (f _)]

theorem statePower_two {d : ℕ} (x : Space d) : statePower 2 x = 1+‖x‖^2 := by
  simp only [statePower,sq_abs,EuclideanSpace.real_norm_sq_eq]

theorem statePower_of_moments {d : ℕ} {u₀ : Space d → ℝ} (hu : Measurable u₀)
    (hpos : ∀ y, 0 ≤ u₀ y) (mass : (∫ y, u₀ y)=1) (mom : AllInitialMoments u₀) (q : ℕ) :
    Integrable (statePower (d := d) q) (densityLaw u₀) := by
  have hi := Integrable.of_integral_ne_zero (show (∫ y,u₀ y)≠0 by rw [mass]; norm_num)
  have hone : Integrable (fun _ : Space d => (1:ℝ)) (densityLaw u₀) :=
    (densityLaw_integrable_iff hu hpos _).mpr (by simpa using hi)
  have hnorm := (densityLaw_integrable_iff hu hpos (fun y => ‖y‖^q)).mpr (mom q)
  have hc (c : Fin d) : Integrable (fun y : Space d => |y c|^q) (densityLaw u₀) := by
    apply hnorm.mono' ((EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.abs.pow q).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      change ‖|y c|^q‖ ≤ ‖y‖^q
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y c) _
  exact hone.add (integrable_finsetSum _ (fun c _ => hc c))

theorem Coupling.initial_statePower {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N)
    {q : ℕ} (hi : Integrable (statePower (d := d) q) (densityLaw u₀)) :
    Integrable (fun ω => statePower q (sys.reference 0 ω i)) P ∧
    (∫ ω, statePower q (sys.reference 0 ω i) ∂P) = ∫ y, statePower q y ∂densityLaw u₀ := by
  have he : (fun ω => statePower q (sys.reference 0 ω i)) =ᵐ[P] (statePower q ∘ sys.driver.initial i) :=
    sys.initial.mono fun ω hw => congrArg (statePower q) (hw i).2
  exact ⟨((sys.law.initial_law i).integrable_comp hi).congr he.symm,
    (integral_congr_ae he).trans ((sys.law.initial_law i).integral_comp hi.aestronglyMeasurable)⟩

/-- Fixed-smoothing finiteness of the planar second moment. The deterministic
clock is obtained from the given reference equation and may depend on the
finite system. This preliminary bound is used only to justify Grönwall. -/
theorem Coupling.planar_second_finite {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u₀ : Space 2 → ℝ} (j : Mollifier 2) {ε χ τ T : ℝ}
    (hε : 0 < ε) (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi)
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (i : Fin N)
    (hi : Integrable (statePower (d := 2) 2) (densityLaw u₀)) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, Integrable (fun ω => ‖sys.reference t ω i‖^2) P ∧
      (∫ ω, ‖sys.reference t ω i‖^2 ∂P) ≤ B := by
  let K := mollify j (planarNewton χ) ε
  let g (t : ℝ) := (amplitude (meanSignal K (sys.density t) 0))^2
  obtain ⟨A,hA,hcomp⟩ := planar_amplitude_comparison j hχ hmax
  obtain ⟨Q,hQ,hclock⟩ := sys.planar_clock_mesh j hε hχ hmax i
  let D := A*(2+2*(ε⁻¹)^2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hm := sys.initial_statePower i hi
  have grow (r : ℝ) (hr : r ∈ Icc 0 T) (ω : Ω) :
      |amplitude (meanSignal K (sys.density r) (sys.reference r ω i))|^2 ≤
      (D*g r)*statePower 2 (sys.reference r ω i) := by
    let y := sys.reference r ω i
    have he := hcomp hε (sys.density_nonneg r hr) (sys.density_mass r hr) (sys.mean_integrable r hr) y 0
    rw [sub_zero] at he
    rw [sq_abs,statePower_two]
    have hb : (1+‖y‖/ε)^2 ≤ (2+2*(ε⁻¹)^2)*(1+‖y‖^2) := by
      rw [div_eq_mul_inv]; nlinarith only [sq_nonneg (1-‖y‖*ε⁻¹),sq_nonneg ‖y‖,sq_nonneg ε⁻¹]
    apply he.trans
    change A*_ * g r ≤ (D*g r)*_
    dsimp only [D]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le) (sq_nonneg _)).trans_eq (by ring)
  have clock (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᶠ n in atTop, meshIntegral (fun r => D*g r) t n ≤ D*Q := by
    filter_upwards [hclock t ht] with n hn
    simpa only [meshIntegral,← mul_sum,mul_left_comm] using mul_le_mul_of_nonneg_left hn hD
  have bound t (ht : t ∈ Icc 0 T) := sys.solution_growth_moment i 0 (by decide) (sys.reference_eq i)
    (fun _ _ _ => sqrt_nonneg _) (sys.mean_amplitude_adapted i) (sys.adapted_reference i)
    (sys.initial.mono fun ω hw => (hw i).2) (fun r => D*g r) (fun r _ => mul_nonneg hD (sq_nonneg _))
    grow hm.1 (mul_nonneg hD hQ) clock ht
  refine ⟨(∫ ω, statePower 2 (sys.reference 0 ω i) ∂P)*exp (gaussianMomentConstant 0*(T+(2:ℝ)*meshStateFactor 2 2*(D*Q))),?_⟩
  intro t ht
  obtain ⟨hi',hb⟩ := bound t ht
  norm_num only [zero_add,Nat.cast_ofNat] at hi' hb
  simp_rw [statePower_two] at hi' hb
  have hmom : Integrable (fun ω => ‖sys.reference t ω i‖^2) P := by
    exact (hi'.sub (integrable_const 1)).congr (ae_of_all _ fun ω => show (1+‖sys.reference t ω i‖^2)-1 = _ by ring)
  refine ⟨hmom,?_⟩
  apply (integral_mono hmom hi' (fun ω => le_add_of_nonneg_left zero_le_one)).trans
  simpa only [statePower_two] using hb

end SignalDiffusion
