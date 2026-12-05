module

public import SignalDiffusion.WeightedFeedback

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset
namespace SignalDiffusion
open RBMProof (Space Batches Mollifier)

theorem planar_weighted_row {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (Y : Fin N → Space 2) {ε L C : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (i : Fin N)
    (hc : batchMean b sh i (fun v => (positionWeight (Y v))^3) ≤ C)
    (hl : batchSignal b sh (cappedInverse ε (3/2)) Y i ≤ C) :
    ∑ v, (positionWeight (Y i)+positionWeight (Y v))*rowWeight b sh (fun z => L/max ‖z‖ ε) Y i v ≤ L*(1+4*C) := by
  let w (v : Fin N) := positionWeight (Y v)
  let f (v : Fin N) := cappedInverse ε (3/2) (Y i-Y v)
  have pair (v : Fin N) := mul_le_mul_of_nonneg_left (planar_pair_weight hε (Y i) (Y v)) hL
  have hs := rowWeight_apply b sh (fun z => L/max ‖z‖ ε) Y i (fun v => w i+w v)
  simp_rw [mul_comm (positionWeight (Y i)+_)]
  rw [hs]
  have h := batchMean_mono b sh i (f := fun v => (L/max ‖Y i-Y v‖ ε)*(w i+w v))
      (g := fun v => L+(2*L)*(w v^3+f v)) (fun v _ => by
    dsimp only [w,f]
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [pair v])
  apply h.trans
  rw [batchMean_affine b hp]
  have he : batchMean b sh i (fun v => w v^3+f v) = batchMean b sh i (fun v => w v^3)+batchSignal b sh (cappedInverse ε (3/2)) Y i := by
    simp only [batchSignal,batchMean,sum_add_distrib,mul_add,f]
  rw [he]; change L+2*L*(_+_) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hc hl) hL]

/-- On good rows, the batch amplitude grows at most linearly in its own
reference position; the other partners enter through their average. -/
theorem planar_good_batch_bound {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (j : Mollifier 2) {χ ε C : ℝ} (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (X Y : Fin N → Space 2) (near : ∀ i, ‖X i-Y i‖ ≤ 1) (i : Fin N)
    (hc : batchMean b sh i (fun v => (positionWeight (Y v))^3) ≤ C) :
    amplitude (batchSignal b sh (mollify j (planarNewton χ) ε) X i) ≤ (6+32*C)*positionWeight (Y i) := by
  have hs := planar_batch_amplitude b hp sh j hχ hmax hε hε₁ X Y near i
  let w := positionWeight (Y i)
  have hw : 1 ≤ w := positionWeight_one _
  have hb := (batchMean_mono b sh i (f := fun v => (positionWeight (Y v))^2) (g := fun v => (positionWeight (Y v))^3)
    (fun v _ => pow_le_pow_right₀ (positionWeight_one _) (by decide))).trans hc
  have h2 : (2:ℝ)+32*C ≤ (6+32*C)^2 := by nlinarith [sq_nonneg C]
  apply (sq_le_sq₀ (show 0 ≤ amplitude _ from sqrt_nonneg _) (mul_nonneg (by positivity) (zero_le_one.trans hw))).mp
  rw [mul_pow]; apply hs.trans
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 32*w^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
  change 2+32*w^2*_ ≤ (6+32*C)^2*w^2
  nlinarith only [h₁,h₂,one_le_pow₀ hw (n := 2)]

theorem planar_exceptional_power {N p : ℕ} (b : Batches N p) (hp : 2 ≤ p) (sh : Equiv.Perm (Fin N))
    (j : Mollifier 2) {χ ε D : ℝ} (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hD : 0 ≤ D) (u : Space 2 → ℝ) (X Y : Fin N → Space 2) (near : ∀ i, ‖X i-Y i‖ ≤ 1)
    (i : Fin N) (hm : amplitude (meanSignal (mollify j (planarNewton χ) ε) u (Y i)) ≤ D*positionWeight (Y i)) (q : ℕ) :
    |amplitude (batchSignal b sh (mollify j (planarNewton χ) ε) X i)-amplitude (meanSignal (mollify j (planarNewton χ) ε) u (Y i))|^q ≤
      (6+D)^q*∑ v, (positionWeight (Y v))^(2*q) := by
  let w (v : Fin N) := positionWeight (Y v)
  obtain ⟨v,_,hbest⟩ := exists_max_image univ w (show (univ : Finset (Fin N)).Nonempty from ⟨i,mem_univ _⟩)
  let U := w v
  have hu : 1 ≤ U := positionWeight_one _
  have hbest' (k : Fin N) : w k ≤ U := hbest k (mem_univ _)
  have hrow := (batchMean_mono b sh i (fun k _ => pow_le_pow_left₀ (zero_le_one.trans (positionWeight_one _)) (hbest' k) 2)).trans_eq (batchMean_const b hp sh i (U^2))
  have hs := planar_batch_amplitude b hp sh j hχ hmax hε hε₁ X Y near i
  let A := amplitude (batchSignal b sh (mollify j (planarNewton χ) ε) X i)
  let B := amplitude (meanSignal (mollify j (planarNewton χ) ε) u (Y i))
  have hA : 0 ≤ A := sqrt_nonneg _
  have hB : 0 ≤ B := sqrt_nonneg _
  have hsq : A ≤ 6*U^2 := by
    apply (sq_le_sq₀ hA (by positivity)).mp
    have hmul := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (positionWeight_one _)) (hbest' i) 2) hrow
      ((batchMean_const b hp sh i 0).symm.le.trans (batchMean_mono b sh i (fun v _ => sq_nonneg _))) (sq_nonneg U)
    change A^2 ≤ 2+32*(w i)^2*_ at hs
    nlinarith only [hs,hmul,one_le_pow₀ hu (n := 4)]
  have hsq' := mul_le_mul_of_nonneg_left ((hbest' i).trans (by simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1≤2))) hD
  have hab : |A-B| ≤ (6+D)*U^2 := by rw [abs_le]; dsimp only [A,B] at *; constructor <;> nlinarith only [hsq,hsq',hm,hA,hB,sq_nonneg U,mul_nonneg hD (sq_nonneg U)]
  apply (pow_le_pow_left₀ (abs_nonneg _) hab q).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => pow_nonneg (zero_le_one.trans (positionWeight_one (Y k))) (2*q)) (mem_univ v)) (by positivity)

end SignalDiffusion
