module

public import SignalDiffusion.PlanarTruncation

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space Batches Mollifier densityLaw BoundedDensity)

theorem Coupling.position_tail {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u₀ K : Space 2 → ℝ} {τ T r R M : ℝ} (sys : Coupling 2 N p Ω P u₀ K τ T response)
    (hr : r ∈ Icc 0 T) (hR : 0 < R) (q : ℕ)
    (hi : Integrable (fun y => (positionWeight y)^q) (densityLaw (sys.density r)))
    (hb : (∫ y, (positionWeight y)^q ∂densityLaw (sys.density r)) ≤ M) :
    P.real {ω | ∃ i, R < positionWeight (sys.reference r ω i)} ≤ (N:ℝ)*(M/R^q) := by
  let F (i : Fin N) (ω : Ω) := (positionWeight (sys.reference r ω i))^q
  let D (i : Fin N) := {ω | R^q ≤ F i ω}
  have hsingle (i : Fin N) : P.real (D i) ≤ M/R^q := by
    rw [le_div_iff₀ (pow_pos hR _),mul_comm]
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => pow_nonneg (zero_le_one.trans (positionWeight_one _)) _)
      ((sys.marginal i r hr).integrable_comp hi) (R^q)).trans
    exact ((sys.marginal i r hr).integral_comp hi.aestronglyMeasurable).le.trans hb
  have hsub : {ω | ∃ i, R < positionWeight (sys.reference r ω i)} ⊆ ⋃ i, D i := by
    rintro ω ⟨i,hi'⟩; exact mem_iUnion.mpr ⟨i,pow_le_pow_left₀ hR.le hi'.le _⟩
  apply ((measureReal_mono (μ := P) hsub).trans (measureReal_iUnion_fintype_le D)).trans
  simpa using sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ => hsingle i)

theorem planar_cap_moments {D : ℝ} (hD : 0 ≤ D) : ∃ V : ℝ, 0 < V ∧
    ∀ {u : Space 2 → ℝ} [IsProbabilityMeasure (densityLaw u)], BoundedDensity u D → ∀ {ε : ℝ}, 0 < ε → ∀ x : Space 2,
    let f (y : Space 2) := cappedInverse ε (3/2) (x-y)
    (∫ y, f y ∂densityLaw u) ≤ V ∧ (∫ y, (f y)^2 ∂densityLaw u) ≤ V*ε^(-(3/2:ℝ)) := by
  obtain ⟨V,hV,hpow⟩ := density_power_envelopes (d := 2) (b := 3/2) (by decide) (by norm_num) (by norm_num) hD
  refine ⟨V,hV,fun {u} _ hu {ε} hε x => ?_⟩
  intro f
  have hmean : (∫ y, f y ∂densityLaw u) ≤ V := by
    rw [densityLaw_integral hu]
    apply (integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hu.nonneg _) (cappedInverse_bound hε (by norm_num : (0:ℝ)≤3/2) _).1)
      (hpow hu x).1 ?_).trans (hpow hu x).2
    filter_upwards [volume.ae_ne x] with y hy
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_nonpos hr (le_max_right ε _) (by norm_num : -(3/2:ℝ)≤0)).trans
      (le_add_of_nonneg_left zero_le_one)) (hu.nonneg y)
  have hf : Integrable f (densityLaw u) := by
    have hm : Measurable f := by dsimp [f,cappedInverse]; fun_prop
    apply (integrable_const (ε^(-(3/2:ℝ)))).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun y => by
      change |cappedInverse ε (3/2) (x-y)| ≤ _
      obtain ⟨hn,hb⟩ := cappedInverse_bound hε (by norm_num : (0:ℝ)≤3/2) (x-y)
      rwa [abs_of_nonneg hn]
  refine ⟨hmean,?_⟩
  have h := integral_mono_of_nonneg (ae_of_all (densityLaw u) fun y => sq_nonneg (f y)) (hf.mul_const (ε^(-(3/2:ℝ))))
    (ae_of_all _ fun y => by
      obtain ⟨hn,hb⟩ := cappedInverse_bound hε (by norm_num : (0:ℝ)≤3/2) (x-y)
      change (f y)^2 ≤ f y*_
      rw [sq]; exact mul_le_mul_of_nonneg_left hb hn)
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right hmean (rpow_pos_of_pos hε _).le)

/-- Convert control of three centered samples into the original three
fixed-time batch statements. -/
def Coupling.planarRows {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space 2 → ℝ} {τ T : ℝ} (sys : Coupling 2 N p Ω P u₀ K τ T response) (ε C δ fail : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, ∃ E : Set Ω, P.real E ≤ fail ∧ ∀ ω ∉ E,
    let Y := sys.reference r ω
    let sh := sys.driver.shuffle ⌊r/τ⌋₊ ω
    ∀ i, batchMean sys.layout sh i (fun v => (positionWeight (Y v))^3) ≤ C ∧
      batchSignal sys.layout sh (cappedInverse ε (3/2)) Y i ≤ C ∧
      positionWeight (Y i)*|batchSignal sys.layout sh K Y i-meanSignal K (sys.density r) (Y i)| ≤ δ

end SignalDiffusion
