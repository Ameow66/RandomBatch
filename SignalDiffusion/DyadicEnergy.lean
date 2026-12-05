module

public import SignalDiffusion.MeshRefinement
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory Set Finset
namespace SignalDiffusion


/-- At fixed mesh size the sampled integrand belongs to time-L², with no
boundedness assumption on the function being sampled. -/
theorem dyadic_sample_memLp (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    MemLp (fun r => f (dyadicLeft t n r)) 2 (volume.restrict (Ioc 0 t)) := by
  have hp : (0:ℝ) < 2^n := by positivity
  let h := t/(2:ℝ)^n
  have hh : 0 < h := div_pos ht hp
  have hlen : ((2^n:ℕ):ℝ)*h = t := by dsimp [h]; push_cast; field_simp
  have hs := integral_on_mesh hh (2^n) (f := fun r => (f (dyadicLeft t n r))^2)
    (fun j => (f ((j:ℝ)*h))^2) (by
      intro j _ r hr
      have he := dyadicLeft_on_subcell ht hh n j 1 (by decide) (by simp [h]) hr
      simp only [Nat.div_one,Nat.cast_one,one_mul] at he
      rw [he])
  have hm : Measurable (fun r => f (dyadicLeft t n r)) := by
    change Measurable ((fun k : ℕ => f (t*(k:ℝ)/2^n)) ∘ (fun r : ℝ => ⌊(2:ℝ)^n*r/t⌋₊))
    exact (measurable_of_countable _).comp (by fun_prop)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hlen ▸ hs.1.1)

/-- A nonnegative SDE amplitude with finite time-square integral is in L².
Nonnegativity recovers path measurability from measurability of its square. -/
theorem memLp_of_integrable_square_nonneg {f : ℝ → ℝ} {μ : Measure ℝ}
    (hpos : ∀ᵐ r ∂μ, 0 ≤ f r) (hs : Integrable (fun r => (f r)^2) μ) : MemLp f 2 μ := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable
  have he : (fun r => Real.sqrt ((f r)^2)) =ᵐ[μ] f := hpos.mono fun r hr => Real.sqrt_sq hr
  exact (memLp_two_iff_integrable_sq (hm.congr he)).mpr hs

/-- For a prefix and a full interval sampled on two different dyadic
partitions, the energy of the difference on a common refinement is at most
twice the sum of the two approximation energies from the SDE definition. -/
theorem common_mesh_discrepancy {t s h : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t)
    (hh : 0 < h) (n v l m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hlen : (l:ℝ)*h = s) (hfull : (m:ℝ)*h = t/2^n) (hpre : (k:ℝ)*h = s/2^v)
    (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 t))) :
    h * ∑ j ∈ range l,
      (f (((j/m:ℕ):ℝ)*((m:ℝ)*h)) - f (((j/k:ℕ):ℝ)*((k:ℝ)*h)))^2 ≤
      2*((∫ r in Ioc 0 t, (f (dyadicLeft t n r)-f r)^2) +
         (∫ r in Ioc 0 s, (f (dyadicLeft s v r)-f r)^2)) := by
  let μ := volume.restrict (Ioc 0 s)
  let A (r : ℝ) := f (dyadicLeft t n r)
  let B (r : ℝ) := f (dyadicLeft s v r)
  have href := integral_on_mesh hh l (f := fun r => (A r-B r)^2)
    (fun j => (f (((j/m:ℕ):ℝ)*((m:ℝ)*h))-f (((j/k:ℕ):ℝ)*((k:ℝ)*h)))^2) (by
      intro j _ r hr
      simp only [A,B,dyadicLeft_on_subcell ht hh n j m hm hfull hr,
        dyadicLeft_on_subcell hs hh v j k hk hpre hr])
  rw [hlen,intervalIntegral.integral_of_le hs.le] at href
  rw [← href.2]
  have hμ : μ ≤ volume.restrict (Ioc 0 t) := Measure.restrict_mono (Ioc_subset_Ioc_right hst) le_rfl
  have hA := (dyadic_sample_memLp f ht n).sub hf
  have hB := (dyadic_sample_memLp f hs v).sub (hf.mono_measure hμ)
  have hAi : Integrable (fun r => (A r-f r)^2) (volume.restrict (Ioc 0 t)) := hA.integrable_sq
  have hBi : Integrable (fun r => (B r-f r)^2) μ := hB.integrable_sq
  have hAi' := hAi.mono_measure hμ
  calc
    _ ≤ ∫ r, 2*((A r-f r)^2+(B r-f r)^2) ∂μ := by
      apply integral_mono href.1.1 ((hAi'.add hBi).const_mul 2)
      intro r
      dsimp
      nlinarith [sq_nonneg (A r+B r-2*f r)]
    _ = 2*((∫ r, (A r-f r)^2 ∂μ) + (∫ r, (B r-f r)^2 ∂μ)) := by
      rw [integral_const_mul,integral_add hAi' hBi]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add_left
      exact setIntegral_mono_set hAi (ae_of_all _ fun r => sq_nonneg _) (ae_of_all _ fun _ hr => ⟨hr.1,hr.2.trans hst⟩)

end SignalDiffusion
