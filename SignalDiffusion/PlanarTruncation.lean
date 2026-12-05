module

public import SignalDiffusion.PlanarBatchBounds
public import SignalDiffusion.ObservableSampling

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Batches Mollifier densityLaw)

def clippedSignal (K : Space 2 → ℝ) (R : ℝ) (z : Space 2 × Space 2) : ℝ :=
  if positionWeight z.1 ≤ R ∧ positionWeight z.2 ≤ R then positionWeight z.1*(K (z.1-z.2)-K z.1) else 0

theorem measurable_clippedSignal {K : Space 2 → ℝ} (hm : Measurable K) (R : ℝ) :
    Measurable (clippedSignal K R) := by
  have hw : Measurable positionWeight := by unfold positionWeight; fun_prop
  apply ((hw.comp measurable_fst).mul ((hm.comp (measurable_fst.sub measurable_snd)).sub (hm.comp measurable_fst))).ite
    ((measurableSet_le (hw.comp measurable_fst) measurable_const).inter
      (measurableSet_le (hw.comp measurable_snd) measurable_const)) measurable_const

/-- Subtracting the value at the tag eliminates spatial growth in the
conditional signal oscillation. The remaining logarithm of the smoothing
length fits inside an arbitrarily small positive power of N. -/
theorem planar_cutoff_oscillation (j : Mollifier 2) {χ β δ : ℝ} (hχ : 0 < χ) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ}, 1 ≤ N → let R := (N:ℝ)^δ
      let K := mollify j (planarNewton χ) ((N:ℝ)^(-β))
      ∀ x y, |K (x-y)-K x| ≤ B*(R+positionWeight y) := by
  obtain ⟨C,hC,modulus⟩ := planar_signal_modulus j hχ
  let k := χ/(2*Real.pi)
  let B := C+k+k*(β/δ)+1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hb : 0 ≤ k*(β/δ) := mul_nonneg hk (div_nonneg hβ.le hδ.le)
  refine ⟨B,by dsimp only [B]; linarith,fun {N} hN => ?_⟩
  intro R K x y
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := one_le_rpow hn hδ.le
  let ε := (N:ℝ)^(-β)
  have he : 0 < ε := rpow_pos_of_pos hn' _
  have he₁ : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hβ.le)
  have hlog : log (1+‖y‖/ε) ≤ log (positionWeight y)+β*log (N:ℝ) := by
    have h := log_le_log (show 0 < 1+‖y‖/ε by positivity) (show 1+‖y‖/ε ≤ positionWeight y/ε by
      dsimp [positionWeight]; rw [add_div]; linarith [(one_le_div he).mpr he₁])
    rw [log_div (zero_lt_one.trans_le (positionWeight_one _)).ne' he.ne',show log ε = -β*log (N:ℝ) from log_rpow hn' _] at h
    linarith
  have hpow := log_le_sub_one_of_pos (rpow_pos_of_pos hn' δ)
  rw [log_rpow hn'] at hpow
  have hsmall : β*log (N:ℝ) ≤ (β/δ)*R := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]; dsimp only [R]; nlinarith only [mul_le_mul_of_nonneg_left hpow hβ.le,hβ]
  have hw := log_le_sub_one_of_pos (zero_lt_one.trans_le (positionWeight_one y))
  have h := modulus he (x-y) x
  rw [show (x-y)-x = -y by abel,norm_neg] at h
  apply h.trans
  have hz : log (1+‖y‖/ε) ≤ positionWeight y+(β/δ)*R := by linarith
  have h₁ : C ≤ C*R := le_mul_of_one_le_right hC hR
  have h₂ : k ≤ B := by dsimp only [B]; linarith
  have h₃ : C+k*(β/δ) ≤ B := by dsimp only [B]; linarith
  nlinarith only [mul_le_mul_of_nonneg_left hz hk,h₁,
    mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans (positionWeight_one y)),mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hR)]

theorem clipped_signal_bound {K : Space 2 → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (osc : ∀ x y, |K (x-y)-K x| ≤ B*(R+positionWeight y)) (z : Space 2 × Space 2) :
    |clippedSignal K R z| ≤ (2*B)*R^2 := by
  unfold clippedSignal
  split
  next h =>
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans (positionWeight_one _))]
    apply (mul_le_mul h.1 (osc _ _) (abs_nonneg _) hR).trans
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 hB) hR]
  next => rw [abs_zero]; positivity

/-- Once all tags lie inside the truncation ball, the only difference
between the centered clipped and true signals is a deterministic marginal
tail. Its bound retains one freely chosen inverse power of the radius. -/
theorem clipped_signal_transfer {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (K u : Space 2 → ℝ) (Y : Fin N → Space 2) {R B M : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hmK : Measurable K) (hmu : Measurable u) (hu : ∀ y, 0 ≤ u y)
    (hq : IsProbabilityMeasure (densityLaw u)) (m : ℕ)
    (hm : Integrable (fun y => (positionWeight y)^(m+1)) (densityLaw u))
    (hM : (∫ y, (positionWeight y)^(m+1) ∂densityLaw u) ≤ M)
    (osc : ∀ x y, |K (x-y)-K x| ≤ B*(R+positionWeight y))
    (hi : ∀ x, Integrable (fun y => K (x-y)*u y))
    (inside : ∀ i, positionWeight (Y i) ≤ R) (i : Fin N) :
    positionWeight (Y i)*|batchSignal b sh K Y i-meanSignal K u (Y i)| ≤
      |rowDeviation b sh (clippedSignal K R) Y (densityLaw u) i| + (2*B*R/R^m)*M := by
  let _ := hq
  let Q := densityLaw u
  let x := Y i
  let w := positionWeight x
  let f (y : Space 2) := w*(K (x-y)-K x)
  let c (y : Space 2) := clippedSignal K R (x,y)
  let A := 2*B*R/R^m
  have hR' := zero_lt_one.trans_le hR
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hw : 0 ≤ w := zero_le_one.trans (positionWeight_one _)
  have hif : Integrable f Q := (((densityLaw_integrable_iff hmu hu _).mpr (hi x)).sub (integrable_const (K x))).const_mul w
  have hic : Integrable c Q := (integrable_const ((2*B)*R^2)).mono'
    ((measurable_clippedSignal hmK R).comp (measurable_const (a := x) |>.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => clipped_signal_bound hB hR'.le osc (x,y))
  have hb (y : Space 2) : ‖f y-c y‖ ≤ A*(positionWeight y)^(m+1) := by
    by_cases h : positionWeight y ≤ R
    · simp [c,clippedSignal,f,x,w,inside,h]
      exact mul_nonneg hA (pow_nonneg (zero_le_one.trans (positionWeight_one _)) _)
    · have hRy : R ≤ positionWeight y := (lt_of_not_ge h).le
      have hmajor := mul_le_mul (inside i) (osc x y) (abs_nonneg _) hR'.le
      rw [show c y=0 by simp [c,clippedSignal,h],sub_zero,Real.norm_eq_abs]
      change |w*(K (x-y)-K x)| ≤ _
      rw [abs_mul,abs_of_nonneg hw]
      apply hmajor.trans
      dsimp only [A]; rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hR' _),pow_succ]
      have hpow := pow_le_pow_left₀ hR'.le hRy m
      have hsum : R*(B*(R+positionWeight y)) ≤ 2*B*R*positionWeight y := by nlinarith only [mul_le_mul_of_nonneg_left hRy (mul_nonneg hB hR'.le)]
      calc _ ≤ (2*B*R*positionWeight y)*(positionWeight y)^m := mul_le_mul hsum hpow (pow_nonneg hR'.le _)
              (mul_nonneg (by positivity) (zero_le_one.trans (positionWeight_one _)))
           _ = _ := by ring
  have htail := norm_integral_le_of_norm_le (f := fun y => f y-c y) (hm.const_mul A) (ae_of_all Q hb)
  rw [integral_sub hif hic,Real.norm_eq_abs] at htail
  have htail' : |(∫ y,f y ∂Q)-(∫ y,c y ∂Q)| ≤ A*(∫ y,(positionWeight y)^(m+1) ∂Q) :=
    htail.trans_eq (integral_const_mul A _)
  have he : ∫ y, f y ∂Q = w*(meanSignal K u x-K x) := by
    dsimp only [f]; rw [integral_const_mul,integral_sub ((densityLaw_integrable_iff hmu hu _).mpr (hi x)) (integrable_const _),
      densityLaw_moment_eq hmu hu,integral_const,probReal_univ,one_smul]; rfl
  have sample : batchMean b sh i (fun v => c (Y v)) = w*(batchSignal b sh K Y i-K x) := by
    have hc' (v : Fin N) : c (Y v)=(-w*K x)+w*K (x-Y v) := by simp [c,clippedSignal,x,w,inside]; ring
    simp only [hc']; rw [batchMean_affine b hp]; dsimp only [batchSignal,x]; ring
  have eq : w*(batchSignal b sh K Y i-meanSignal K u x) =
      rowDeviation b sh (clippedSignal K R) Y Q i - ((∫ y, f y ∂Q)-(∫ y,c y ∂Q)) := by
    change _ = (batchMean b sh i (fun v => c (Y v))-_)-_
    rw [sample,he]; ring
  change w*|batchSignal b sh K Y i-meanSignal K u x| ≤ _
  rw [← abs_of_nonneg hw,← abs_mul,eq]
  exact (abs_sub _ _).trans (add_le_add_right (htail'.trans (mul_le_mul_of_nonneg_left hM hA)) _)

end SignalDiffusion
