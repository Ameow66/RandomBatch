module

public import SignalDiffusion.BatchTransfer
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Set
open Real (exp exp_pos exp_add exp_le_exp)
open scoped BigOperators
namespace SignalDiffusion
open RBMProof (Batches Space)

theorem amplitude_derivative (v : ℝ) :
    HasDerivAt amplitude (-(exp (-v)) / amplitude v) v := by
  have h := (((hasDerivAt_id v).neg.exp.const_mul 2).const_add 2).sqrt
    (by change 2 + 2 * exp (-v) ≠ 0; positivity)
  change HasDerivAt (fun y => Real.sqrt (2+2*exp (-y))) _ v
  convert h using 1
  · rfl
  · simp [amplitude, div_eq_mul_inv]
    ring

theorem amplitude_derivative_bound {L x : ℝ} (hx : L ≤ x) :
    |-(exp (-x)) / amplitude x| ≤ exp (-L/2) := by
  have hpos : 0 < amplitude x := by unfold amplitude; positivity
  rw [abs_div, abs_neg, abs_of_pos (exp_pos _), abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : -x/2 ≤ -L/2)) hpos.le)
  have he : exp (-x/2) * exp (-x/2) = exp (-x) := by rw [← exp_add]; congr 1; ring
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hs : (amplitude x)^2 = 2+2*exp (-x) := Real.sq_sqrt (by positivity)
  nlinarith [exp_pos (-x), exp_pos (-x/2)]

theorem amplitude_lipschitz_above {L x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    |amplitude x - amplitude y| ≤ exp (-L/2) * |x-y| := by
  exact (convex_Ici L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (amplitude_derivative z).hasDerivWithinAt)
    (fun _ hz => amplitude_derivative_bound hz) hy hx

def rowWeight {N p d : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (L : Space d → ℝ) (Y : Fin N → Space d) (i j : Fin N) : ℝ :=
  if j ∈ b.partners π i then ((p-1 : ℕ) : ℝ)⁻¹ * L (Y i - Y j) else 0

theorem rowWeight_symmetric {N p d : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    {L : Space d → ℝ} (heven : ∀ z, L (-z) = L z) (Y : Fin N → Space d) (i j : Fin N) :
    rowWeight b π L Y i j = rowWeight b π L Y j i := by
  have he := heven (Y j-Y i)
  rw [neg_sub] at he
  simp only [rowWeight, partners_symmetric b π i j, he]

theorem rowWeight_apply {N p d : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (L : Space d → ℝ) (Y : Fin N → Space d) (i : Fin N) (h : Fin N → ℝ) :
    ∑ j, rowWeight b π L Y i j * h j =
      batchMean b π i (fun j => L (Y i-Y j)*h j) := by
  classical
  unfold rowWeight batchMean
  simp only [ite_mul, zero_mul, mul_assoc]
  rw [Finset.sum_ite_mem]
  simp [Finset.mul_sum]

/-- Equations (5)--(6): feedback and reference sampling at the same batch. -/
theorem split_signal {N p d : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (K u : Space d → ℝ) (X Y : Fin N → Space d) (i : Fin N) :
    batchSignal b π K X i - meanSignal K u (Y i) =
      batchMean b π i (fun j => K (X i-X j) - K (Y i-Y j)) +
      (batchSignal b π K Y i - meanSignal K u (Y i)) := by
  simp only [batchSignal,batchMean, Finset.sum_sub_distrib,mul_sub]
  ring

/-- Position error while each label is within ε of its reference. -/
theorem feedback_le {N p d : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (K L : Space d → ℝ) (hL : ∀ z, 0 ≤ L z) {ε : ℝ} (X Y : Fin N → Space d)
    (near : ∀ i, ‖X i-Y i‖ ≤ ε)
    (slope : ∀ z h, ‖h‖ ≤ 2*ε → |K (z+h)-K z| ≤ L z * ‖h‖) (i : Fin N) :
    |batchMean b π i (fun j => K (X i-X j)-K (Y i-Y j))| ≤
      ∑ j, rowWeight b π L Y i j * (‖X i-Y i‖ + ‖X j-Y j‖) := by
  rw [rowWeight_apply]
  unfold batchMean
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p-1 : ℕ) : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let h := (X i-Y i)-(X j-Y j)
  have hnorm : ‖h‖ ≤ ‖X i-Y i‖+‖X j-Y j‖ := norm_sub_le _ _
  have hs := slope (Y i-Y j) h (hnorm.trans (by linarith [near i, near j]))
  have he : Y i-Y j+h = X i-X j := by dsimp [h]; abel
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hnorm (hL _))

end SignalDiffusion
