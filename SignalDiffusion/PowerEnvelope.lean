module

public import SignalDiffusion.UniformRows
public import RBMProof.Drift

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace SignalDiffusion
open RBMProof (Space BoundedDensity densityLaw)

def cappedInverse {d : ℕ} (ε a : ℝ) (z : Space d) : ℝ := (max ε ‖z‖)^(-a)

theorem cappedInverse_bound {d : ℕ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (z : Space d) :
    0 ≤ cappedInverse ε a z ∧ cappedInverse ε a z ≤ ε^(-a) :=
  ⟨(rpow_pos_of_pos (hε.trans_le (le_max_left ..)) _).le,
    rpow_le_rpow_of_nonpos hε (le_max_left ..) (neg_nonpos.mpr ha)⟩

/-- Local density integrability at any power below the dimension yields a
variance estimate. The positive part is zero below the variance threshold. -/
theorem capped_square_bound {d : ℕ} {ε a b : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {z : Space d} (hz : z ≠ 0) :
    (1+cappedInverse ε a z)^2 ≤ 4*ε^(-max (2*a-b) 0)*(1+‖z‖^(-b)) := by
  let u := max ε ‖z‖
  let v := max (2*a-b) 0
  have hr := norm_pos_iff.mpr hz
  have hu : 0 < u := hε.trans_le (le_max_left ..)
  have hv : 0 ≤ v := le_max_right .. 
  have hscale : 1 ≤ ε^(-v) := one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (neg_nonpos.mpr hv)
  have hx : 0 < ‖z‖^(-b) := rpow_pos_of_pos hr _
  change (1+u^(-a))^2 ≤ 4*ε^(-v)*(1+‖z‖^(-b))
  by_cases hu₁ : u ≤ 1
  · have hbig := one_le_rpow_of_pos_of_le_one_of_nonpos hu hu₁ (neg_nonpos.mpr ha)
    have hsq : (u^(-a))^2 ≤ ε^(-v)*‖z‖^(-b) := calc
      _ = u^(-(2*a)) := by rw [← rpow_natCast,← rpow_mul hu.le]; congr 1; push_cast; ring
      _ ≤ u^(-v+-b) := rpow_le_rpow_of_exponent_ge hu hu₁ (by dsimp [v]; linarith [le_max_left (2*a-b) 0])
      _ ≤ _ := by
        rw [rpow_add hu]
        exact mul_le_mul (rpow_le_rpow_of_nonpos hε (le_max_left ..) (neg_nonpos.mpr hv))
          (rpow_le_rpow_of_nonpos hr (le_max_right ..) (neg_nonpos.mpr hb)) (rpow_pos_of_pos hu _).le (by positivity)
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+u^(-a)) (by linarith : 1+u^(-a) ≤ 2*u^(-a)) 2
    nlinarith only [he,hsq,hscale]
  · have hsmall := rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hu₁) (neg_nonpos.mpr ha)
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+u^(-a)) (by linarith : 1+u^(-a) ≤ 2) 2
    nlinarith only [he,hscale,mul_nonneg (rpow_pos_of_pos hε (-v)).le hx.le]

theorem densityLaw_integral {d : ℕ} {D : ℝ} {u : Space d → ℝ} (hu : BoundedDensity u D)
    (f : Space d → ℝ) : ∫ y, f y ∂densityLaw u = ∫ y, u y * f y := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu.nonneg _),smul_eq_mul]

theorem density_power_envelopes {d : ℕ} (hd : 1 ≤ d) {b D : ℝ} (hb : 0 ≤ b) (hb' : b < d)
    (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {u : Space d → ℝ}, BoundedDensity u D → ∀ x : Space d,
      Integrable (fun y => u y*(1+‖x-y‖^(-b))) ∧ (∫ y, u y*(1+‖x-y‖^(-b))) ≤ B := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨B,hB,h⟩ := RBMProof.boundedDensity_power (n := n) hb (by exact_mod_cast hb') hD
  refine ⟨1+B,by linarith,fun {u} hu x => ?_⟩
  obtain ⟨hi,he⟩ := h hu x
  simp only [mul_add,mul_one]
  refine ⟨hu.integrable.add hi,?_⟩
  rw [integral_add hu.integrable hi,hu.mass]
  linarith

theorem density_capped_variance {d : ℕ} (hd : 1 ≤ d) {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : b < d) (hD : 0 ≤ D) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : Space d → ℝ}, BoundedDensity u D →
      ∀ f : Space d → ℝ, (∀ z, |f z| ≤ K₀*(1+cappedInverse ε a z)) → ∀ x,
        (∫ y, (f (x-y))^2 ∂densityLaw u) ≤ V₀*ε^(-max (2*a-b) 0) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨B,hB,h⟩ := density_power_envelopes hd hb hb' hD
  refine ⟨K₀^2*4*B,by positivity,fun {ε} hε hε₁ {u} hu f hf x => ?_⟩
  let A := K₀^2*4*ε^(-max (2*a-b) 0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hi,he⟩ := h hu x
  rw [densityLaw_integral hu]
  have hdom : ∀ᵐ y ∂volume, u y*(f (x-y))^2 ≤ A*(u y*(1+‖x-y‖^(-b))) := by
    filter_upwards [volume.ae_ne x] with y hy
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hf (x-y)) 2
    rw [sq_abs,mul_pow] at hs
    have hx := capped_square_bound hε hε₁ ha hb (sub_ne_zero.mpr hy.symm)
    have hsum := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))) (hu.nonneg y)
    dsimp only [A]; linarith only [hsum]
  have hle := integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hu.nonneg y) (sq_nonneg _))
    (hi.const_mul A) hdom
  rw [integral_const_mul] at hle
  apply (hle.trans (mul_le_mul_of_nonneg_left he hA)).trans_eq
  dsimp [A]; ring

end SignalDiffusion
