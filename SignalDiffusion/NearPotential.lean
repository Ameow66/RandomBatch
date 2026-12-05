module

public import SignalDiffusion.RawPotential
public import RBMProof.MollifiedForce

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem scaled_potential_ball {d : ℕ} (hd : 1 ≤ d) {a C : ℝ} (ha : 0 ≤ a) (had : a < d)
    (hC : 0 < C) {K : Space d → ℝ} (hm : Measurable K)
    (size : ∀ z ≠ 0, |K z| ≤ C*(1+‖z‖^(-a))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x : Space d,
      IntegrableOn (fun z => K (x-ε • z)) (ball 0 4) ∧
      ∫ z in ball 0 4, |K (x-ε • z)| ≤ B*ε^(-a) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let U := ball (0 : Space d) 4
  obtain ⟨B,hB,h⟩ := translated_power_ball hd ha had 4
  refine ⟨C*(volume.real U+B),mul_nonneg hC.le (add_nonneg measureReal_nonneg hB),fun {ε} hε hε₁ x => ?_⟩
  let y := ε⁻¹ • x
  have he (z : Space d) : x-ε • z = ε • (y-z) := by simp [y,smul_sub,smul_smul,hε.ne']
  have hscale : 1 ≤ ε^(-a) := one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (neg_nonpos.mpr ha)
  have hi := (h y).1
  have hone : IntegrableOn (fun _ : Space d => (1:ℝ)) U := integrableOn_const (measure_ball_lt_top ..).ne
  have hmaj := (hone.add (hi.const_mul (ε^(-a)))).const_mul C
  have dom : ∀ᵐ z ∂volume.restrict U, |K (x-ε • z)| ≤ C*(1+ε^(-a)*‖y-z‖^(-a)) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne y)] with z hz
    have hn : x-ε • z ≠ 0 := by rw [he]; exact smul_ne_zero hε.ne' (sub_ne_zero.mpr hz.symm)
    have hp := size _ hn
    rw [he z] at hp ⊢
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hε,mul_rpow hε.le (norm_nonneg _)] using hp
  have hm' : Measurable (fun z => K (x-ε • z)) := hm.comp (measurable_const.sub (measurable_id.const_smul ε))
  have hInt : IntegrableOn (fun z => K (x-ε • z)) U :=
    hmaj.mono' hm'.aestronglyMeasurable.restrict dom
  refine ⟨hInt,(integral_mono_ae hInt.norm hmaj dom).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hone (hi.const_mul _),integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]
  have h₁ := mul_le_mul_of_nonneg_left (h y).2 (rpow_pos_of_pos hε (-a)).le
  have h₂ := mul_le_mul_of_nonneg_left hscale (measureReal_nonneg (μ := volume) (s := U))
  rw [mul_one] at h₂
  apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) hC.le).trans_eq
  ring

theorem mollifier_weight_bounds {d : ℕ} (j : Mollifier d) :
    ∃ B : ℝ, 0 < B ∧ (∀ z, |j.weight z| ≤ B) ∧ ∀ x y, |j.weight x-j.weight y| ≤ B*‖x-y‖ := by
  have hs : HasCompactSupport j.weight := HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1)
    (fun z hz => j.outside_ball z (by simpa using hz))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous j.smooth.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs j.smooth (by simp)
  let B := max M (L:ℝ)+1
  have hl : (L:ℝ) ≤ B := (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨B,by dsimp [B]; linarith [le_max_right M (L:ℝ),L.coe_nonneg],
    fun z => (hM z).trans ((le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)),
    fun x y => (hL.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

/-- Shift the integration variable before taking increments. At small
separations the derivative falls on the smooth mollifier, which costs
exactly one inverse power of the smoothing length. -/
theorem mollified_global_bounds {d : ℕ} (hd : 1 ≤ d) {a C : ℝ} (ha : 0 ≤ a) (had : a < d)
    (hC : 0 < C) (j : Mollifier d) {K : Space d → ℝ} (hm : Measurable K)
    (size : ∀ z ≠ 0, |K z| ≤ C*(1+‖z‖^(-a))) :
    ∃ G : ℝ, 0 < G ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x h : Space d, ‖h‖ ≤ 2*ε →
      |mollify j K ε x| ≤ G*ε^(-a) ∧
      |mollify j K ε (x+h)-mollify j K ε x| ≤ G*ε^(-(a+1))*‖h‖ := by
  obtain ⟨B,hB,hball⟩ := scaled_potential_ball hd ha had hC hm size
  obtain ⟨L,hL,hj,hlip⟩ := mollifier_weight_bounds j
  let G := L*B+1
  have hG : L*B ≤ G := le_add_of_nonneg_right zero_le_one
  refine ⟨G,by dsimp [G]; positivity,fun {ε} hε hε₁ x h hh => ?_⟩
  let U := ball (0 : Space d) 4
  let v := ε⁻¹ • h
  let f (z : Space d) := K (x-ε • z)
  have hm' : Measurable f := hm.comp (measurable_const.sub (measurable_id.const_smul ε))
  have hi : IntegrableOn f U := (hball hε hε₁ x).1
  have hmass : (∫ z in U, |f z|) ≤ B*ε^(-a) := (hball hε hε₁ x).2
  have hv : ‖v‖ = ε⁻¹*‖h‖ := by rw [show v = ε⁻¹ • h from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
  have hv' : ‖v‖ ≤ 2 := by rw [hv,← div_eq_inv_mul]; exact (div_le_iff₀ hε).mpr hh
  have hmv (z : Space d) : x+h-ε • (z+v) = x-ε • z := by simp [v,smul_add,smul_smul,hε.ne']
  have trunc (u : Space d) (hu : ‖u‖ ≤ 2) :
      (∫ z, j.weight (z+u)*f z) = ∫ z in U, j.weight (z+u)*f z := by
    symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hrad : 4 ≤ ‖z‖ := by simpa [U] using hz
    have hrad' : ‖z‖ ≤ ‖z+u‖+‖u‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (z+u) u
    have hfar : 1 < ‖z+u‖ := by linarith
    simp [j.outside_ball _ hfar]
  have hzero : mollify j K ε x = ∫ z in U, j.weight z*f z := by simpa only [add_zero,mollify,f] using trunc 0 (by simp)
  have hshift : mollify j K ε (x+h) = ∫ z in U, j.weight (z+v)*f z := by
    rw [← trunc v hv']
    have he := integral_add_right_eq_self (μ := volume) (fun z : Space d => j.weight z*K (x+h-ε • z)) v
    simpa only [hmv,f,mollify] using he.symm
  have hW (u : Space d) : IntegrableOn (fun z => j.weight (z+u)*f z) U := by
    apply (hi.norm.const_mul L).mono' ((j.smooth.continuous.measurable.comp
      (measurable_id.add_const u)).mul hm').aestronglyMeasurable.restrict
    exact ae_of_all _ fun z => by
      change ‖j.weight (z+u)*f z‖ ≤ _
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (hj (z+u)) (abs_nonneg (f z))
  have hW₀ : IntegrableOn (fun z => j.weight z*f z) U := by simpa using hW 0
  constructor
  · rw [hzero,← Real.norm_eq_abs]
    have he := norm_integral_le_of_norm_le (f := fun z => j.weight z*f z) (hi.norm.const_mul L) (ae_of_all (volume.restrict U) fun z => by
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (hj z) (abs_nonneg (f z)))
    apply he.trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hmass hL.le).trans (by rw [← mul_assoc]; gcongr)
  · rw [hshift,hzero,← integral_sub (hW v) hW₀,← Real.norm_eq_abs]
    have he := norm_integral_le_of_norm_le (f := fun z => j.weight (z+v)*f z-j.weight z*f z) (hi.norm.const_mul (L*‖v‖))
      (ae_of_all (volume.restrict U) fun z => by
        have hinc := hlip (z+v) z
        rw [add_sub_cancel_left] at hinc
        simpa only [Pi.sub_apply,← sub_mul,Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right hinc (abs_nonneg (f z)))
    apply he.trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hmass (mul_nonneg hL.le (norm_nonneg _))).trans
    rw [hv,show -(a+1) = -a + (-1) by ring,rpow_add hε,rpow_neg_one]
    calc (L*(ε⁻¹*‖h‖))*(B*ε^(-a)) = (L*B)*(ε^(-a)*ε⁻¹)*‖h‖ := by ring
         _ ≤ _ := by gcongr

end SignalDiffusion
