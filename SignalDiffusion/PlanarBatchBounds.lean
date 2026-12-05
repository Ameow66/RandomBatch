module

public import SignalDiffusion.PlanarSlope
public import SignalDiffusion.ReferenceMoments
public import SignalDiffusion.SingularRows

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset
namespace SignalDiffusion
open RBMProof (Space Batches Mollifier)

def positionWeight (x : Space 2) := 1+‖x‖

theorem positionWeight_one (x : Space 2) : 1 ≤ positionWeight x :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem batchMean_const {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (i : Fin N) (v : ℝ) : batchMean b sh i (fun _ => v) = v := by
  have hn : ((p-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  simp [batchMean,hn]

theorem batchMean_mono {N p : ℕ} (b : Batches N p) (sh : Equiv.Perm (Fin N)) (i : Fin N)
    {f g : Fin N → ℝ} (h : ∀ j ∈ b.partners sh i, f j ≤ g j) : batchMean b sh i f ≤ batchMean b sh i g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem batchMean_affine {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (i : Fin N) (f : Fin N → ℝ) (c a : ℝ) :
    batchMean b sh i (fun j => c+a*f j) = c+a*batchMean b sh i f := by
  have hc := batchMean_const b hp sh i c
  simp only [batchMean,sum_add_distrib,← mul_sum,mul_add] at hc ⊢
  rw [hc]; ring

theorem planar_pair_weight {ε : ℝ} (hε : 0 < ε) (x y : Space 2) :
    (positionWeight x + positionWeight y)/max ‖x-y‖ ε ≤
      1+2*((positionWeight y)^3+cappedInverse ε (3/2) (x-y)) := by
  let r := max ‖x-y‖ ε
  let w := positionWeight y
  have hr : 0 < r := hε.trans_le (le_max_right ..)
  have hw : 0 ≤ w := zero_le_one.trans (positionWeight_one _)
  have hi : cappedInverse ε (3/2) (x-y) = r^(-(3/2:ℝ)) := by simp [cappedInverse,r,max_comm]
  have hs : (r^(-(1/2:ℝ)))^2 = r⁻¹ := by rw [← rpow_natCast,← rpow_mul hr.le]; norm_num; exact rpow_neg_one _
  have hb : w*r⁻¹ ≤ w^3+r^(-(3/2:ℝ)) := by
    by_cases h : w ≤ r^(-(1/2:ℝ))
    · apply (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)).trans
      rw [← rpow_neg_one,← rpow_add hr,show -(1/2:ℝ)+(-1)= -(3/2) by ring]
      exact le_add_of_nonneg_left (pow_nonneg hw _)
    · have h' := pow_le_pow_left₀ (rpow_pos_of_pos hr _).le (le_of_not_ge h) 2
      rw [hs] at h'
      nlinarith only [mul_le_mul_of_nonneg_left h' hw,(rpow_pos_of_pos hr (-(3/2:ℝ))).le]
  have hnum : positionWeight x+positionWeight y ≤ r+2*w := by
    dsimp [w,positionWeight,r]; linarith [norm_sub_norm_le x y,le_max_left ‖x-y‖ ε]
  rw [hi]
  apply (div_le_div_of_nonneg_right hnum hr.le).trans
  calc (r+2*w)/r = 1+2*(w*r⁻¹) := by field_simp
       _ ≤ _ := by linarith only [hb]

/-- The polynomial partner observable controls the row of diffusion
amplitudes. The log tangent line also applies to an empirical probability
measure, including at the largest strength allowed by the theorem. -/
theorem planar_batch_amplitude {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (j : Mollifier 2) {χ ε : ℝ} (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (X Y : Fin N → Space 2) (near : ∀ i, ‖X i-Y i‖ ≤ 1) (i : Fin N) :
    (amplitude (batchSignal b sh (mollify j (planarNewton χ) ε) X i))^2 ≤
      2+ 32*(positionWeight (Y i))^2 * batchMean b sh i (fun v => (positionWeight (Y v))^2) := by
  let K := mollify j (planarNewton χ) ε
  let w (v : Fin N) := positionWeight (Y v)
  let M := 16*(w i)^2*batchMean b sh i (fun v => (w v)^2)
  have hw (v) : 1 ≤ w v := positionWeight_one _
  have hw2 (v) : 1 ≤ (w v)^2 := one_le_pow₀ (hw v)
  have hm : 1 ≤ batchMean b sh i (fun v => (w v)^2) := (batchMean_const b hp sh i 1).symm.le.trans (batchMean_mono b sh i (fun v _ => hw2 v))
  have hM : 0 < M := by dsimp [M]; exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (hw2 i))) (zero_lt_one.trans_le hm)
  have hk : 0 ≤ χ/(2*Real.pi) := by positivity
  have hk' : χ/(2*Real.pi) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have dom (v) : -K (X i-X v) ≤ (log M-1)+(16*(w i)^2/M)*(w v)^2 := by
    let z := X i-X v
    have hlen : 1+‖z‖ ≤ 4*(w i)*(w v) := by
      have h₁ := norm_sub_norm_le (X i) (Y i)
      have h₂ := norm_sub_norm_le (X v) (Y v)
      have hprod := mul_nonneg (norm_nonneg (Y i)) (norm_nonneg (Y v))
      dsimp [z,w,positionWeight]; nlinarith [near i,near v,norm_sub_le (X i) (X v),hprod,norm_nonneg (Y i),norm_nonneg (Y v)]
    have hz : 0 < 1+‖z‖ := by positivity
    have ha : -K z ≤ 2*log (1+‖z‖) := by
      dsimp only [K]; rw [mollify_planar,neg_mul,neg_neg]
      apply (mul_le_mul_of_nonneg_left (planar_log_upper j hε hε₁ z) hk).trans
      exact mul_le_mul_of_nonneg_right hk' (log_nonneg (le_add_of_nonneg_right (norm_nonneg _)))
    have tan := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hz) hM)
    rw [log_div (sq_pos_of_pos hz).ne' hM.ne',log_pow] at tan
    have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.le hlen 2) hM.le
    rw [show (4*w i*w v)^2/M = (16*(w i)^2/M)*(w v)^2 by ring] at hdiv
    change -K z ≤ _
    push_cast at tan; linarith only [ha,tan,hdiv]
  have he : -batchSignal b sh K X i ≤ log M := by
    have h := batchMean_mono b sh i (fun v _ => dom v)
    rw [batchMean_affine b hp] at h
    have heq : batchMean b sh i (fun v => -K (X i-X v)) = -batchSignal b sh K X i := by simp [batchMean,batchSignal]
    rw [heq] at h
    apply h.trans_eq
    rw [div_mul_eq_mul_div,← show M = 16*(w i)^2*batchMean b sh i (fun v => (w v)^2) from rfl,div_self hM.ne']
    ring
  have hx := exp_le_exp.mpr he
  rw [exp_log hM] at hx
  change (amplitude (batchSignal b sh K X i))^2 ≤ _
  rw [amplitude,sq_sqrt (by positivity)]; dsimp only [M,w] at hx; linarith

end SignalDiffusion
