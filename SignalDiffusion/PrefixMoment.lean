module

public import SignalDiffusion.RoundedCrossing
public import SignalDiffusion.MomentLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Moment inequality for a random number of mesh increments. Only the decision
to include the next increment must have a past-measurable version. -/
theorem Coupling.predictable_prefix_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    (l : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (a : ℕ → Ω → ℝ) (J : Ω → ℕ)
    (hJ : ∀ ω, J ω ≤ l)
    (seen : ∀ j < l, ∃ B : Set Ω, MeasurableSet[sys.filtration ((j:ℝ)*h)] B ∧
      ∀ᵐ ω ∂P, (ω ∈ B ↔ j < J ω))
    (hm : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (a j))
    (hi : ∀ j < l, Integrable (fun ω => if j < J ω then |a j ω|^(k+2) else 0) P) :
    let W := sys.driver.noise i c
    let M (ω : Ω) := ∑ j ∈ range (J ω), a j ω *
      (W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω)
    Integrable (fun ω => |M ω|^(k+2)) P ∧
      (∫ ω, |M ω|^(k+2) ∂P) ≤
      Real.exp (gaussianMomentConstant k*((l:ℝ)*h))*(gaussianMomentConstant k*h)*
        ∑ j ∈ range l, ∫ ω, (if j < J ω then |a j ω|^(k+2) else 0) ∂P := by
  classical
  intro W M
  let B (j : ℕ) := if hj : j < l then (seen j hj).choose else ∅
  have hB (j : ℕ) (hj : j < l) : MeasurableSet[sys.filtration ((j:ℝ)*h)] (B j) := by
    simpa only [B,dite_eq_left hj] using (seen j hj).choose_spec.1
  have he (j : ℕ) (hj : j < l) : ∀ᵐ ω ∂P, (ω ∈ B j ↔ j < J ω) := by
    simpa only [B,dite_eq_left hj] using (seen j hj).choose_spec.2
  let b (j : ℕ) := (B j).indicator (a j)
  have heq (j : ℕ) (hj : j < l) : (fun ω => |b j ω|^(k+2)) =ᵐ[P]
      (fun ω => if j < J ω then |a j ω|^(k+2) else 0) := by
    filter_upwards [he j hj] with ω hw
    by_cases hz : j < J ω <;> simp [b,hw,hz]
  have mesh := sys.predictable_mesh_moment i c k even l hh hh' b
    (fun j hj => (hm j hj).indicator (hB j hj)) (fun j hj => (hi j hj).congr (heq j hj).symm)
  let G (j : ℕ) (ω : Ω) := W (((j+1:ℕ):ℝ)*h).toNNReal ω - W ((j:ℝ)*h).toNNReal ω
  have hEq : (fun ω => |∑ j ∈ range l, b j ω * G j ω|^(k+2)) =ᵐ[P] (fun ω => |M ω|^(k+2)) := by
    filter_upwards [ae_all_iff.mpr (fun (j : Fin l) => he j.val j.isLt)] with ω hw
    have eq (j : ℕ) (hj : j ∈ range l) : b j ω*G j ω = if j < J ω then a j ω*G j ω else 0 := by
      have h := hw ⟨j,Finset.mem_range.mp hj⟩
      by_cases hz : j < J ω <;> simp [b,h,hz]
    rw [sum_congr rfl eq,sum_before_index _ (hJ ω)]
  refine ⟨mesh.1.congr hEq,?_⟩
  rw [← integral_congr_ae hEq]
  apply mesh.2.trans_eq
  congr 1
  exact sum_congr rfl fun j hj => integral_congr_ae (heq j (Finset.mem_range.mp hj))

end SignalDiffusion
