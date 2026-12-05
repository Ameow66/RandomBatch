module

public import SignalDiffusion.SignalError

@[expose] public section
noncomputable section
open scoped BigOperators
namespace SignalDiffusion
open RBMProof (Batches Space)

theorem pair_power (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a+b)^q ≤ 2^q * (a^q+b^q) := by
  have f (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hle : u ≤ v) :
      (u+v)^q ≤ 2^q * (u^q+v^q) := by
    calc
      _ ≤ (2*v)^q := pow_le_pow_left₀ (add_nonneg hu hv) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (pow_nonneg hu _)
  rcases le_total a b with h | h
  · exact f a b ha hb h
  · simpa only [add_comm b a, add_comm (b^q) (a^q)] using f b a hb ha h

/-- Deterministic coefficient estimate in the final section of the note, for
a potential with a common lower bound on both signals. The hypotheses on the
two batch observables concern the reference configuration only. -/
theorem amplitude_moment_of_signal_difference {d N p : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (K u L : Space d → ℝ) (X Y : Fin N → Space d) {ε C δ gain : ℝ} {amp : ℝ → ℝ}
    (nonneg : ∀ z, 0 ≤ L z) (even : ∀ z, L (-z) = L z) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (near : ∀ i, ‖X i-Y i‖ ≤ ε)
    (slope : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ L z * ‖h‖)
    (rows : ∀ i, ∑ j, rowWeight b π L Y i j ≤ C)
    (noise : ∀ i, |batchSignal b π K Y i - meanSignal K u (Y i)| ≤ δ)
    (hgain : 0 ≤ gain) (control : ∀ i, |amp (batchSignal b π K X i)-amp (meanSignal K u (Y i))| ≤
      gain*|batchSignal b π K X i-meanSignal K u (Y i)|) (m : ℕ) :
    ∑ i, |amp (batchSignal b π K X i)-amp (meanSignal K u (Y i))|^(m+1)
      ≤ (gain * 2)^(m+1) *
        ((2*C)^(m+1) * ∑ i, ‖X i-Y i‖^(m+1) + (N:ℝ)*δ^(m+1)) := by
  classical
  let e (i : Fin N) := ‖X i-Y i‖
  let w := rowWeight b π L Y
  have hw (i j) : 0 ≤ w i j := by
    dsimp [w,rowWeight]
    split
    · exact mul_nonneg (by positivity) (nonneg _)
    · exact le_rfl
  let v (i j : Fin N) := w i j + if i=j then C else 0
  have hv (i j) : 0 ≤ v i j := add_nonneg (hw i j) (by split <;> positivity)
  have hs (i j) : v i j = v j i := by
    dsimp only [v,w]
    rw [rowWeight_symmetric b π even Y i j]
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]
  have hr (i) : ∑ j, v i j ≤ 2*C := by
    simp only [v,Finset.sum_add_distrib]
    simpa using (show (∑ j, w i j) + C ≤ 2*C by linarith [rows i])
  let F (i : Fin N) := ∑ j, v i j * e j
  have hF (i) : 0 ≤ F i := Finset.sum_nonneg fun j _ => mul_nonneg (hv i j) (norm_nonneg _)
  have hfb (i) : |batchMean b π i (fun j => K (X i-X j)-K (Y i-Y j))| ≤ F i := by
    apply (feedback_le b π K L nonneg X Y near slope i).trans
    change (∑ j, w i j * (e i + e j)) ≤ ∑ j, (w i j + if i=j then C else 0) * e j
    simp only [mul_add,add_mul,Finset.sum_add_distrib,← Finset.sum_mul,ite_mul,zero_mul]
    simp
    linarith [mul_le_mul_of_nonneg_right (rows i) (norm_nonneg (X i-Y i))]
  let M := gain
  have hM : 0 ≤ M := hgain
  have hlocal (i) :
      |amp (batchSignal b π K X i)-amp (meanSignal K u (Y i))| ≤ M*(F i+δ) := by
    apply (control i).trans
    apply mul_le_mul_of_nonneg_left _ hM
    rw [split_signal b π K u X Y i]
    exact (abs_add_le ..).trans (add_le_add (hfb i) (noise i))
  have hsum := symmetric_batch_power v e m (mul_nonneg (by norm_num) hC) hv hs hr (fun i => norm_nonneg _)
  calc
    _ ≤ ∑ i, (M*2)^(m+1) * ((F i)^(m+1)+δ^(m+1)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (pow_le_pow_left₀ (abs_nonneg _) (hlocal i) (m+1)).trans
      simp only [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (pair_power _ _ (hF i) hδ _) (pow_nonneg hM _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hsum _) (pow_nonneg (mul_nonneg hM (by norm_num)) _)

theorem amplitude_moment_on_good {d N p : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (K u L : Space d → ℝ) (X Y : Fin N → Space d) {ε lower C δ : ℝ}
    (nonneg : ∀ z, 0 ≤ L z) (even : ∀ z, L (-z) = L z) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (near : ∀ i, ‖X i-Y i‖ ≤ ε)
    (slope : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ L z * ‖h‖)
    (rows : ∀ i, ∑ j, rowWeight b π L Y i j ≤ C)
    (noise : ∀ i, |batchSignal b π K Y i - meanSignal K u (Y i)| ≤ δ)
    (loX : ∀ i, lower ≤ batchSignal b π K X i) (loY : ∀ i, lower ≤ meanSignal K u (Y i))
    (m : ℕ) :
    ∑ i, |amplitude (batchSignal b π K X i)-amplitude (meanSignal K u (Y i))|^(m+1)
      ≤ (Real.exp (-lower/2) * 2)^(m+1) *
        ((2*C)^(m+1) * ∑ i, ‖X i-Y i‖^(m+1) + (N:ℝ)*δ^(m+1)) :=
  amplitude_moment_of_signal_difference b π K u L X Y nonneg even hC hδ near slope rows noise
    (Real.exp_pos _).le (fun i => amplitude_lipschitz_above (loX i) (loY i)) m

end SignalDiffusion
