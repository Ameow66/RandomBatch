module

public import SignalDiffusion.PlanarBatchBounds
public import SignalDiffusion.AmplitudeMoment

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset
namespace SignalDiffusion
open RBMProof (Space Batches)

theorem amplitude_lipschitz_from_values {x y M : ℝ} (hx : amplitude x ≤ M) (hy : amplitude y ≤ M) :
    |amplitude x-amplitude y| ≤ M*|x-y| := by
  have h (u : ℝ) : exp (-u/2) ≤ amplitude u := by
    have he : exp (-u/2)^2=exp (-u) := by rw [sq,← exp_add]; congr 1; ring
    have hs : (amplitude u)^2=2+2*exp (-u) := sq_sqrt (by positivity)
    apply (sq_le_sq₀ (exp_pos _).le (show 0 ≤ amplitude u from sqrt_nonneg _)).mp
    rw [he,hs]; linarith [exp_pos (-u)]
  apply (amplitude_lipschitz_above (min_le_left x y) (min_le_right x y)).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy]; exact (h x).trans hx
  · rw [min_eq_right hxy]; exact (h y).trans hy

theorem weighted_amplitude_feedback {d N p : ℕ} (b : Batches N p) (sh : Equiv.Perm (Fin N))
    (K u L : Space d → ℝ) (X Y : Fin N → Space d) (w : Fin N → ℝ) {ε C D δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ z, 0 ≤ L z) (even : ∀ z, L (-z)=L z)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (near : ∀ i, ‖X i-Y i‖ ≤ ε)
    (slope : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ L z*‖h‖)
    (rows : ∀ i, ∑ j, (w i+w j)*rowWeight b sh L Y i j ≤ C)
    (noise : ∀ i, w i*|batchSignal b sh K Y i-meanSignal K u (Y i)| ≤ δ)
    (hb : ∀ i, amplitude (batchSignal b sh K X i) ≤ D*w i)
    (hm : ∀ i, amplitude (meanSignal K u (Y i)) ≤ D*w i) (m : ℕ) :
    ∑ i, |amplitude (batchSignal b sh K X i)-amplitude (meanSignal K u (Y i))|^(m+1) ≤
      (D*2)^(m+1)*((2*C)^(m+1)*∑ i, ‖X i-Y i‖^(m+1)+(N:ℝ)*δ^(m+1)) := by
  classical
  let e (i) := ‖X i-Y i‖
  let l := rowWeight b sh L Y
  let A (i j) := (w i+w j)*l i j
  let V (i j) := A i j+if i=j then C else 0
  have hl (i j) : 0 ≤ l i j := by dsimp [l,rowWeight]; split <;> first | positivity | exact mul_nonneg (by positivity) (hL _)
  have hA (i j) : 0 ≤ A i j := mul_nonneg (add_nonneg (hw _) (hw _)) (hl _ _)
  have hV (i j) : 0 ≤ V i j := add_nonneg (hA _ _) (by split <;> positivity)
  have hsym (i j) : V i j=V j i := by
    dsimp only [V,A,l]; rw [rowWeight_symmetric b sh even Y i j,add_comm (w i) (w j)]
    by_cases h : i=j
    · subst j; rfl
    · simp [h,Ne.symm h]
  have hrow i : ∑ j, V i j ≤ 2*C := by simp only [V,sum_add_distrib]; simpa using (by linarith [rows i] : (∑ j, A i j)+C ≤ 2*C)
  let F (i) := ∑ j, V i j*e j
  have hF i : 0 ≤ F i := sum_nonneg fun j _ => mul_nonneg (hV i j) (norm_nonneg _)
  have hfb (i) : w i*|batchMean b sh i (fun j => K (X i-X j)-K (Y i-Y j))| ≤ F i := by
    apply (mul_le_mul_of_nonneg_left (feedback_le b sh K L hL X Y near slope i) (hw i)).trans
    rw [mul_sum]
    have hterm (j) : w i*(l i j*(e i+e j)) ≤ A i j*(e i+e j) := by
      dsimp only [A,l,e]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hw j)) (hl i j))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    apply (sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ => hterm j)).trans
    dsimp only [F,V]; simp only [mul_add,add_mul,sum_add_distrib,← sum_mul,ite_mul,zero_mul]
    simp; linarith [mul_le_mul_of_nonneg_right (rows i) (norm_nonneg (X i-Y i))]
  have hlocal (i) : |amplitude (batchSignal b sh K X i)-amplitude (meanSignal K u (Y i))| ≤ D*(F i+δ) := by
    apply (amplitude_lipschitz_from_values (hb i) (hm i)).trans
    rw [mul_assoc,split_signal]
    apply mul_le_mul_of_nonneg_left _ hD
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (hw i)).trans
    rw [mul_add]; exact add_le_add (hfb i) (noise i)
  have htot := symmetric_batch_power V e m (mul_nonneg (by norm_num) hC) hV hsym hrow (fun i => norm_nonneg _)
  calc
    _ ≤ ∑ i, (D*2)^(m+1)*(F i^(m+1)+δ^(m+1)) := by
      apply sum_le_sum; intro i _
      apply (pow_le_pow_left₀ (abs_nonneg _) (hlocal i) _).trans
      simp only [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (pair_power _ _ (hF i) hδ _) (pow_nonneg hD _)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left htot _) (pow_nonneg (by positivity) _)

end SignalDiffusion
