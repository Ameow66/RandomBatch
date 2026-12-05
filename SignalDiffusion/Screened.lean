module

public import SignalDiffusion.Kernels
public import RBMProof.HeatResolvent
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace SignalDiffusion
open RBMProof (Space)

private def gauss (a b t : ℝ) := t^(-(a+1))*exp (-(b/t))

private theorem gauss_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi 0, gauss a b t) = Gamma a / b^a := by
  have h := (RBMProof.heatMultiplier_time_form a b 0 hb).symm.trans (RBMProof.heatMultiplier_zero a b ha hb)
  simp only [zero_mul,neg_zero,exp_zero,mul_one] at h
  change b^a/Gamma a * (∫ t in Ioi 0, gauss a b t) = 1 at h
  field_simp [ne_of_gt (Gamma_pos_of_pos ha)] at h
  exact (eq_div_iff (rpow_pos_of_pos hb a).ne').mpr (by linarith)

private theorem gauss_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (gauss a b) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((gauss_mass ha hb).trans_ne (div_pos (Gamma_pos_of_pos ha)
    (rpow_pos_of_pos hb _)).ne')

private def profile (a r : ℝ) := ∫ t in Ioi 0, exp (-t)*t^(-a)*exp (-(r^2/4/t))

private def integrandDeriv (a r t : ℝ) := -(r/2)*exp (-t)*gauss a (r^2/4) t

private theorem kernel_factor {a t r : ℝ} (ht : 0 < t) :
    exp (-t)*t^(-a)*exp (-(r^2/4/t)) = (t*exp (-t))*gauss a (r^2/4) t := by
  unfold gauss
  rw [show -(a+1) = -a-1 by ring,rpow_sub_one ht.ne']
  field_simp

private theorem profile_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t => exp (-t)*t^(-a)*exp (-(r^2/4/t))) (Ioi 0) := by
  apply (gauss_int ha (show 0 < r^2/4 by positivity)).mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hg : 0 ≤ gauss a (r^2/4) t := by unfold gauss; positivity
    rw [kernel_factor ht',Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hg)]
    apply mul_le_of_le_one_left hg
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp t]

private theorem profile_derivative {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (profile a) (∫ t in Ioi 0, integrandDeriv a r t) r ∧
    ContinuousAt (fun z => ∫ t in Ioi 0, integrandDeriv a z t) r := by
  let U := Ioo (r/2) (2*r)
  have hU : U ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  let bound := fun t => r * gauss a ((r/2)^2/4) t
  have hbi : IntegrableOn bound (Ioi 0) := (gauss_int ha (by positivity)).const_mul r
  have hb (t : ℝ) (ht : 0 < t) (z : ℝ) (hz : z ∈ U) : ‖integrandDeriv a z t‖ ≤ bound t := by
    obtain ⟨hl,hu⟩ := hz
    have hz' : 0 ≤ z := by linarith
    have hpow : (r/2)^2 ≤ z^2 := by gcongr
    have he : exp (-(z^2/4/t)) ≤ exp (-((r/2)^2/4/t)) := by gcongr
    have hpre : z/2 * exp (-t) ≤ r := (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by linarith))).trans (by linarith)
    simp only [integrandDeriv,gauss,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (exp_pos _),
      abs_of_nonneg (rpow_nonneg ht.le _),abs_of_nonneg (show 0 ≤ z/2 by positivity)]
    dsimp [bound,gauss]
    gcongr
  have hme (z : ℝ) : AEStronglyMeasurable (integrandDeriv a z) (volume.restrict (Ioi 0)) := by
    unfold integrandDeriv gauss; fun_prop
  have hforall := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  constructor
  · apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun z t => exp (-t)*t^(-a)*exp (-(z^2/4/t))) (F' := integrandDeriv a) hU
      (.of_forall fun _ => by fun_prop) (profile_int ha hr) (hme r)
      (hforall.mono fun t ht z hz => hb t ht z hz) hbi ?_).2
    filter_upwards [hforall] with t ht
    intro z _
    have h := (((((hasDerivAt_id z).pow 2).div_const 4).div_const t).neg.exp).const_mul (exp (-t)*t^(-a))
    convert h using 1
    · rfl
    · unfold integrandDeriv gauss
      have ht' : 0 < t := ht
      rw [show -(a+1) = -a-1 by ring,rpow_sub_one ht'.ne']
      simp
      ring
  · apply continuousAt_of_dominated (.of_forall hme) _ hbi
    · exact ae_of_all _ fun t => by unfold integrandDeriv gauss; fun_prop
    · filter_upwards [hU] with z hz
      exact hforall.mono fun t ht => hb t ht z hz

private def sizeConstant (a : ℝ) := Gamma a * (4:ℝ)^a

private theorem gauss_radius {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ t in Ioi 0, gauss a (r^2/4) t) = sizeConstant a * r^(-(2*a)) := by
  rw [gauss_mass ha (by positivity),div_rpow (sq_nonneg r) (by norm_num),
    ← rpow_natCast r 2, ← rpow_mul hr.le,rpow_neg hr.le]
  unfold sizeConstant
  push_cast
  field_simp

private theorem profile_slope {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    |deriv (profile a) r| ≤ sizeConstant a * r^(1-2*a) := by
  rw [(profile_derivative ha hr).1.deriv]
  have hg := gauss_int ha (show 0 < r^2/4 by positivity)
  have h := norm_integral_le_of_norm_le (hg.const_mul r) (f := integrandDeriv a r) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    have hn : 0 ≤ gauss a (r^2/4) t := by unfold gauss; positivity
    simp only [integrandDeriv,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (exp_pos _),abs_of_nonneg hn,
      abs_of_nonneg (show 0 ≤ r/2 by positivity)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by linarith))).trans (by linarith)) hn)
  rw [integral_const_mul,gauss_radius ha hr] at h
  apply h.trans_eq
  rw [rpow_sub hr,rpow_one,rpow_neg hr.le]
  ring

private theorem profile_value {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    profile a r ≤ sizeConstant a * r^(-(2*a)) := by
  rw [← gauss_radius ha hr]
  apply integral_mono_ae (profile_int ha hr) (gauss_int ha (by positivity))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  rw [kernel_factor ht']
  apply mul_le_of_le_one_left (by unfold gauss; positivity)
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith [add_one_le_exp t]

private theorem profile_near {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    profile a r ≤ sizeConstant (a-1) * r^(2-2*a) := by
  have ha' : 0 < a-1 := by linarith
  rw [show 2-2*a = -(2*(a-1)) by ring,← gauss_radius ha' hr]
  apply integral_mono_ae (profile_int (by linarith) hr) (gauss_int ha' (by positivity))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  unfold gauss
  rw [sub_add_cancel]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact mul_le_of_le_one_left (rpow_nonneg ht'.le _) (exp_le_one_iff.mpr (by linarith))

private theorem profile_planar {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    profile 1 r ≤ profile 1 1 + sizeConstant 1 * |log r| := by
  let F (z : ℝ) := profile 1 z + sizeConstant 1 * log z
  have hF (z : ℝ) (hz : 0 < z) : HasDerivAt F
      (deriv (profile 1) z + sizeConstant 1 * z⁻¹) z := by
    exact ((profile_derivative zero_lt_one hz).1.differentiableAt.hasDerivAt).add
      ((hasDerivAt_log hz.ne').const_mul _)
  have hmono : MonotoneOn F (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hF z (interior_subset hz)).differentiableAt.differentiableWithinAt) (by
      intro z hz
      have hz' : 0 < z := interior_subset hz
      rw [(hF z hz').deriv]
      have h := profile_slope zero_lt_one hz'
      norm_num [rpow_neg hz'.le] at h
      linarith [(abs_le.mp h).1])
  have h := hmono hr zero_lt_one hr'
  dsimp [F] at h
  simp only [log_one,mul_zero,add_zero] at h
  rw [abs_of_nonpos (log_nonpos hr.le hr')]
  linarith

private theorem profile_smooth {a : ℝ} (ha : 0 < a) : ContDiffOn ℝ 1 (profile a) (Ioi 0) := by
  rw [show (1 : ℕ∞ω) = 0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun z hz => (profile_derivative ha hz).1.differentiableAt.differentiableWithinAt,
    fun h => (by simp at h),contDiffOn_zero.mpr ?_⟩
  exact (show ContinuousOn (fun z => ∫ t in Ioi 0, integrandDeriv a z t) (Ioi 0) from
    fun z hz => (profile_derivative ha hz).2.continuousWithinAt).congr
      fun z hz => (profile_derivative ha hz).1.deriv

/-- The scalar heat-resolvent formula for the screened potential satisfies
the entire bounded-below kernel assumption, including the planar logarithm
and the derivative estimate away from the pole. -/
theorem screened_envelope {d : ℕ} (hd : 2 ≤ d) {χ : ℝ} (hχ : 0 < χ) :
    NewtonianEnvelope (screened (d := d) χ) := by
  let a := (d:ℝ)/2
  let k := χ*(4*Real.pi)^(-a)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hdbl : 2*a = (d:ℝ) := by dsimp [a]; ring
  have hsize (b : ℝ) (hb : 0 < b) : 0 < sizeConstant b := by
    unfold sizeConstant; exact mul_pos (Gamma_pos_of_pos hb) (rpow_pos_of_pos (by norm_num) _)
  let G (x : Space d) := k * profile a ‖x‖
  have hid (x : Space d) (hx : x ≠ 0) : screened χ x = G x := by
    simp only [screened,ite_eq_right hx,G,k,profile,mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← mul_assoc 4 Real.pi t,mul_rpow (by positivity : 0 ≤ 4*Real.pi) (le_of_lt ht),
      show -(d:ℝ)/2 = -a by dsimp [a]; ring,
      show -(‖x‖^2)/(4*t) = -(‖x‖^2/4/t) by ring]
    ring
  have hEq (x : Space d) (hx : x ≠ 0) : screened χ =ᶠ[𝓝 x] G :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hx) fun y hy => hid y hy
  have hreg (x : Space d) (hx : x ≠ 0) : ContDiffAt ℝ 1 G x :=
    contDiffAt_const.mul (((profile_smooth ha).contDiffAt (isOpen_Ioi.mem_nhds
      (norm_pos_iff.mpr hx))).comp x (contDiffAt_norm ℝ hx))
  have hgrad (x : Space d) (hx : x ≠ 0) : ‖fderiv ℝ (screened χ) x‖ ≤
      (k * sizeConstant a) * ‖x‖^(1-(d:ℝ)) := by
    have hr := norm_pos_iff.mpr hx
    have hn := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
    have h := (((profile_derivative ha hr).1.differentiableAt.hasDerivAt.comp_hasFDerivAt
      x hn.hasFDerivAt).const_mul k)
    rw [(hEq x hx).fderiv_eq,show fderiv ℝ G x = _ from h.fderiv,norm_smul,norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hk]
    have hn' : ‖fderiv ℝ (norm : Space d → ℝ) x‖ ≤ 1 :=
      NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := Space d))
    have hsl := profile_slope ha hr
    rw [hdbl] at hsl
    calc
      _ ≤ k * ((sizeConstant a * ‖x‖^(1-(d:ℝ)))*1) := by
        gcongr
        exact mul_nonneg (hsize a ha).le (rpow_nonneg hr.le _)
      _ = _ := by ring
  let C := 1 + k*(sizeConstant a + |sizeConstant (a-1)| + |profile 1 1| + sizeConstant 1)
  have hc : 0 < C := by
    have h₁ := hsize a ha
    have h₂ := hsize 1 zero_lt_one
    dsimp [C]; positivity
  have hka : k*sizeConstant a ≤ C := by
    dsimp [C]; nlinarith [mul_nonneg hk.le (abs_nonneg (sizeConstant (a-1))),
      mul_nonneg hk.le (abs_nonneg (profile 1 1)),mul_nonneg hk.le (hsize 1 zero_lt_one).le]
  have hkb : k*sizeConstant (a-1) ≤ C := by
    dsimp [C]; nlinarith [mul_nonneg hk.le (hsize a ha).le,
      mul_le_mul_of_nonneg_left (le_abs_self (sizeConstant (a-1))) hk.le,
      mul_nonneg hk.le (abs_nonneg (profile 1 1)),mul_nonneg hk.le (hsize 1 zero_lt_one).le]
  have hval (x : Space d) (hx : x ≠ 0) : |screened χ x| = k*profile a ‖x‖ := by
    rw [abs_of_nonneg (screened_nonneg hχ.le x),hid x hx]
  refine ⟨fun x hx => ((hreg x hx).congr_of_eventuallyEq (hEq x hx)).contDiffWithinAt,C,hc,
    fun x => (neg_nonpos.mpr hc.le).trans (screened_nonneg hχ.le x),?_,?_⟩
  · intro x hr
    have hpos := zero_lt_one.trans_le hr
    have hx := norm_pos_iff.mp hpos
    rw [hval x hx]
    have hv := (profile_value ha hpos).trans (mul_le_of_le_one_right (hsize a ha).le
      (rpow_le_one_of_one_le_of_nonpos hr (by linarith)))
    exact ⟨(mul_le_mul_of_nonneg_left hv hk.le).trans hka, (hgrad x hx).trans
      ((mul_le_of_le_one_right (mul_nonneg hk.le (hsize a ha).le)
        (rpow_le_one_of_one_le_of_nonpos hr (by linarith))).trans hka)⟩
  · intro x hr hr'
    have hx := norm_pos_iff.mp hr
    refine ⟨(hgrad x hx).trans (mul_le_mul_of_nonneg_right hka (rpow_nonneg hr.le _)),?_⟩
    rw [hval x hx]
    by_cases htwo : d = 2
    · have ha1 : a = 1 := by dsimp [a]; rw [htwo]; norm_num
      rw [ite_eq_left htwo,ha1]
      apply (mul_le_mul_of_nonneg_left (profile_planar hr hr') hk.le).trans
      have hkp : k * profile 1 1 ≤ C := by
        dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (profile 1 1)) hk.le,
          mul_nonneg hk.le (abs_nonneg (sizeConstant (a-1))),mul_nonneg hk.le (hsize a ha).le,
          mul_nonneg hk.le (hsize 1 zero_lt_one).le]
      rw [ha1] at hka
      calc
        _ = k * profile 1 1 + (k*sizeConstant 1)*|log ‖x‖| := by ring
        _ ≤ C + C*|log ‖x‖| := add_le_add hkp (mul_le_mul_of_nonneg_right hka (abs_nonneg _))
        _ = _ := by ring
    · rw [ite_eq_right htwo]
      have hgt : (2:ℝ) < d := by exact_mod_cast (show 2 < d by omega)
      have hv := profile_near (a := a) (by dsimp [a]; linarith) hr
      rw [hdbl] at hv
      exact (mul_le_mul_of_nonneg_left hv hk.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkb (rpow_nonneg hr.le _))

end SignalDiffusion
