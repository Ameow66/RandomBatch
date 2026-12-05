module

public import SignalDiffusion.ReferenceLawMoment
public import SignalDiffusion.TrajectoryMoment

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier densityLaw)

theorem solvesIto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (W : ℝ → Ω → Space d) (ξ : Ω → Space d) (T : ℝ) :
    SolvesIto P T W (fun _ _ => 0) (fun _ => ξ) ξ := by
  constructor
  · simp
  · intro t _ η hη
    simp [hη.not_ge]
  · intro t _ η hη
    simp [itoSum,hη.not_ge]

theorem norm_sq_split {d : ℕ} (x y : Space d) : ‖x‖^2 ≤ 2*‖y‖^2+2*‖x-y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ ‖x-y‖+‖y‖ by simpa only [sub_add_cancel] using norm_add_le (x-y) y) 2
  nlinarith only [h,sq_nonneg (‖x-y‖-‖y‖)]

/-- Uniform second moment for the planar reference law. The constant
depends on T and the initial law; all fixed-smoothing clock bounds disappear. -/
theorem planar_uniform_second {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ T : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hT : 0 < T)
    (hi : Integrable (statePower (d := 2) 2) (densityLaw u₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ : ℝ}, 0 < ε → ε ≤ 1 → ∀ {N p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (i : Fin N)
    (t : ℝ), t ∈ Icc 0 T → Integrable (fun ω => ‖sys.reference t ω i‖^2) P ∧
      (∫ ω, ‖sys.reference t ω i‖^2 ∂P) ≤ B := by
  let M := ∫ y, statePower 2 y ∂densityLaw u₀
  have hM : 0 ≤ M := integral_nonneg fun _ => zero_le_one.trans (statePower_one_le ..)
  let c := gaussianMomentConstant 0
  have hc : 0 ≤ c := gaussianMomentConstant_nonneg _
  let C := 1+4*exp (c*T)*c
  have hC : 0 < C := by dsimp [C]; positivity
  let A := 2*M+C*8*T
  let L := 12*C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2*A*exp (2*L*T),by positivity,fun {ε τ} hε hε₁ {N p Ω} _ {P} _ sys i => ?_⟩
  let Y (r : ℝ) (ω : Ω) := sys.reference r ω i
  let K := mollify j (planarNewton χ) ε
  let a (r : ℝ) (ω : Ω) := amplitude (meanSignal K (sys.density r) (Y r ω))
  let F (r : ℝ) := ∫ ω, ‖Y r ω‖^2 ∂P
  have hF (r : ℝ) : 0 ≤ F r := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨Mε,finite⟩ := sys.planar_second_finite j hε hχ hmax i hi
  have init := sys.initial_statePower i hi
  have hinit : F 0 ≤ M := by
    apply (integral_mono (finite 0 ⟨le_rfl,hT.le⟩).1 init.1 (fun ω => ?_)).trans init.2.le
    rw [statePower_two]; exact le_add_of_nonneg_left zero_le_one
  have sources (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun ω => |a r ω|^2) P ∧
      (∫ ω, |a r ω|^2 ∂P) ≤ 8+12*F r := by
    have law := sys.marginal i r hr
    have hme : Measurable (sys.density r) := sys.density_measurable.comp (measurable_const.prodMk measurable_id)
    have hm₂ : AEStronglyMeasurable (fun y : Space 2 => ‖y‖^2) (densityLaw (sys.density r)) := by fun_prop
    have hilaw : Integrable (fun y => ‖y‖^2) (densityLaw (sys.density r)) := by
      rw [← law.map_eq]; exact (integrable_map_measure (law.map_eq.symm ▸ hm₂) law.aemeasurable).mpr (finite r hr).1
    have he : F r = ∫ y, ‖y‖^2*sys.density r y := (law.integral_comp hm₂).trans
      (densityLaw_moment_eq hme (sys.density_nonneg r hr) _)
    have hbound (ω : Ω) : |a r ω|^2 ≤ (8+6*F r)+6*‖Y r ω‖^2 := by
      have h := planar_diffusion_second_moment j hε hε₁ hχ hmax (sys.density_nonneg r hr) (sys.density_mass r hr)
        ((densityLaw_integrable_iff hme (sys.density_nonneg r hr) _).mp hilaw) (Y r ω) (sys.mean_integrable r hr _)
      simp only [sq_abs]; rw [← he] at h; dsimp only [a,K,Y] at *; linarith
    have hdom : Integrable (fun ω => (8+6*F r)+6*‖Y r ω‖^2) P :=
      (integrable_const _).add ((finite r hr).1.const_mul 6)
    have ha := (sys.mean_amplitude_adapted i r hr).mono (sys.filtration.le _) le_rfl
    have hai : Integrable (fun ω => |a r ω|^2) P := by
      apply hdom.mono' ((continuous_abs.measurable.comp ha).pow_const 2).aestronglyMeasurable
      exact ae_of_all _ fun ω => by
        change ‖|a r ω|^2‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hbound ω
    refine ⟨hai,(integral_mono hai hdom hbound).trans_eq ?_⟩
    rw [integral_add (integrable_const _) ((finite r hr).1.const_mul 6),integral_const,probReal_univ,one_smul,integral_const_mul]
    dsimp only [F]; ring
  suffices all : ∀ t ∈ Icc 0 T, F t ≤ 2*A*exp (2*L*T) from fun t ht => ⟨(finite t ht).1,all t ht⟩
  apply moment_gronwall_comparison hT.le hA hL (fun r _ => hF r) (fun r hr => (finite r hr).2)
  intro t ht S hS hs
  by_cases hz : t=0
  · subst t
    simp only [intervalIntegral.integral_same,mul_zero,add_zero]
    dsimp only [A]; linarith [mul_nonneg (by positivity : 0 ≤ C*8) hT.le]
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  let H (r : ℝ) := 8+12*(S*exp (2*L*r))
  have hH : Continuous H := by dsimp [H]; fun_prop
  have hmono : Monotone H := fun x y hxy => by dsimp [H]; gcongr
  let Q := ∫ r in (0:ℝ)..t, H r
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg ht.1 fun r _ => by dsimp [H]; positivity
  have budget (n : ℕ) : meshIntegral (fun r => ∫ ω, |a r ω|^2 ∂P) t n ≤ Q :=
    meshIntegral_le_majorant ht' n hH hmono (fun r hr => (sources r ⟨hr.1,hr.2.trans ht.2⟩).2.trans (by dsimp [H]; gcongr; exact hs r hr))
  let ξ := sys.driver.initial i
  have hiξ : Integrable (fun ω => ‖ξ ω‖^2) P := (finite 0 ⟨le_rfl,hT.le⟩).1.congr
    (sys.initial.mono fun ω hw => congrArg (fun x : Space 2 => ‖x‖^2) (hw i).2)
  have hξ : (∫ ω, ‖ξ ω‖^2 ∂P) = F 0 := integral_congr_ae (sys.initial.mono fun ω hw => congrArg (fun x : Space 2 => ‖x‖^2) (hw i).2.symm)
  have coord (v : Fin 2) : Integrable (fun ω => |(Y t ω-ξ ω) v|^2) P ∧
      (∫ ω, |(Y t ω-ξ ω) v|^2 ∂P) ≤ exp (c*t)*c*Q := by
    apply sys.synchronous_moment i v 0 (by decide) (sys.reference_eq i) (solvesIto_zero _ ξ T)
      (by simpa only [sub_zero] using sys.mean_amplitude_adapted i) ht hQ
    · intro r hr; simpa only [sub_zero,zero_add,a,K,Y,show responseAmplitude expResponse = amplitude from rfl] using (sources r ⟨hr.1,hr.2.trans ht.2⟩).1
    · simpa only [sub_zero,zero_add,meshIntegral,a,K,Y,show responseAmplitude expResponse = amplitude from rfl] using (Eventually.of_forall budget)
  have hzsum (ω : Ω) : ‖Y t ω-ξ ω‖^2 = ∑ v, |(Y t ω-ξ ω) v|^2 := by simp [EuclideanSpace.real_norm_sq_eq]
  have hid : Integrable (fun ω => ‖Y t ω-ξ ω‖^2) P := by simp_rw [hzsum]; exact integrable_finsetSum _ (fun v _ => (coord v).1)
  have hd : (∫ ω, ‖Y t ω-ξ ω‖^2 ∂P) ≤ 2*(exp (c*t)*c*Q) := by
    simp_rw [hzsum]; rw [integral_finsetSum _ (fun v _ => (coord v).1)]
    simpa using sum_le_sum (s := (univ : Finset (Fin 2))) fun v _ => (coord v).2
  have hf := integral_mono (finite t ht).1 ((hiξ.const_mul 2).add (hid.const_mul 2)) (fun ω => norm_sq_split (Y t ω) (ξ ω))
  simp only [Pi.add_apply,integral_add (hiξ.const_mul 2) (hid.const_mul 2),integral_const_mul,hξ] at hf
  have hcoef : 4*exp (c*t)*c ≤ C := by
    dsimp [C]; have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)
    linarith [mul_le_mul_of_nonneg_right he hc]
  have heQ : Q = 8*t+12*(∫ r in (0:ℝ)..t, S*exp (2*L*r)) := by
    dsimp [Q,H]; rw [intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun r : ℝ => 12*(S*exp (2*L*r))) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]; ring
  have htop : F t ≤ 2*M+C*Q := by dsimp only [F] at *; nlinarith only [hf,hξ,hd,hinit,mul_le_mul_of_nonneg_right hcoef hQ]
  rw [heQ] at htop
  dsimp only [A,L] at *
  nlinarith only [htop,mul_le_mul_of_nonneg_left ht.2 hC.le]

end SignalDiffusion
