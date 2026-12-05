module

public import SignalDiffusion.GridTrajectory
public import SignalDiffusion.StoppedIto

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

theorem Coupling.firstCrossing_aemeasurable {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (hT : 0 ≤ T) (a : ℝ) : AEMeasurable (firstCrossing sys.particle sys.reference T a) P := by
  let S := firstCrossing sys.particle sys.reference T a
  have hrange (ω : Ω) : S ω ∈ Icc 0 T := firstCrossing_bounds _ _ hT ω
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Iic
  intro r
  by_cases hr : r < 0
  · have he : S ⁻¹' Iic r = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hw => hr.not_ge ((hrange ω).1.trans hw)
    exact he ▸ nullMeasurableSet_empty
  by_cases hTr : T ≤ r
  · have he : S ⁻¹' Iic r = univ := eq_univ_of_forall fun ω => (hrange ω).2.trans hTr
    exact he ▸ nullMeasurableSet_univ
  obtain ⟨B,hB,he⟩ := sys.observable_before_crossing (le_of_not_gt hr) (lt_of_not_ge hTr) a
  exact ⟨Bᶜ,(sys.filtration.le _ _ hB).compl,sys.continuous_paths.mono fun ω hw => by
    change (S ω ≤ r) ↔ ω ∉ B
    rw [he ω hw,not_lt]⟩

/-- Direct fine-grid stopping for unbounded amplitudes. Integrability is
required only on the part of each trajectory before the first crossing.
There is no moment assumption on either amplitude after that time. -/
theorem Coupling.localized_stopped_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {t Q : ℝ} (ht : 0 < t) (htT : t ≤ T) (a : ℝ)
    (hi : ∀ r ∈ Ico 0 t, Integrable (fun ω => if r < firstCrossing sys.particle sys.reference T a ω
      then |sys.amplitudeError i r ω|^(k+2) else 0) P)
    (hQ : 0 ≤ Q) (budget : ∃ᶠ n in atTop, meshIntegral (sys.beforeMoment i a (k+2)) t n ≤ Q) :
    let S := firstCrossing sys.particle sys.reference T a
    let Z (ω : Ω) := |(sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i) c|^(k+2)
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ exp (gaussianMomentConstant k*t)*gaussianMomentConstant k*Q := by
  intro S Z
  let pick := crossingIndex S t ht
  let h (n : ℕ) := t/(2:ℝ)^n
  let time (n : ℕ) (ω : Ω) := ((pick n ω).val:ℝ)*h n
  let W := fun r : ℝ => sys.driver.noise i c r.toNNReal
  let M (n : ℕ) (ω : Ω) := leftSum W (sys.amplitudeError i) (h n) (pick n ω).val ω
  let V (n : ℕ) (ω : Ω) := (sys.particle (time n ω) ω i-sys.reference (time n ω) ω i) c
  let X (ω : Ω) := (sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i) c
  have hx := sys.grid_trajectory_limit i c (sys.particle_eq i) (fun _ _ _ => sqrt_nonneg _)
    (sys.batch_amplitude_adapted i) (sys.initial.mono fun ω hw => (hw i).1) ht htT pick
  have hy := sys.grid_trajectory_limit i c (sys.reference_eq i) (fun _ _ _ => sqrt_nonneg _)
    (sys.mean_amplitude_adapted i) (sys.initial.mono fun ω hw => (hw i).2) ht htT pick
  have hz : TendstoInMeasure P (fun n ω => M n ω-V n ω) atTop (fun _ => 0) := by
    have he := sub_in_probability hx hy
    simp only [sub_zero] at he
    apply he.congr_left
    intro n
    filter_upwards with ω
    dsimp only [M,V,W,time,h,leftSum,amplitudeError]
    simp only [PiLp.sub_apply,sub_mul,sum_sub_distrib]; ring
  have hr (n : ℕ) (ω : Ω) : time n ω ∈ Icc 0 T := by
    have hj : ((pick n ω).val:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.le_of_lt_succ (pick n ω).isLt
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.le (by positivity)),?_⟩
    exact ((mul_le_mul_of_nonneg_right hj (div_nonneg ht.le (by positivity))).trans_eq
      (show (2:ℝ)^n*(t/2^n)=t by field_simp)).trans htT
  have hv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (X ω)) := by
    filter_upwards [sys.continuous_paths] with ω hw
    have hs := firstCrossing_bounds (a := a) sys.particle sys.reference (ht.le.trans htT) ω
    have hu : min t (S ω) ∈ Icc 0 T := ⟨le_min ht.le hs.1,(min_le_left ..).trans htT⟩
    have htend := tendsto_nhdsWithin_iff.mpr ⟨rounded_crossing_limit S ht ω hs.1,Eventually.of_forall (fun n => hr n ω)⟩
    exact (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
      ((((hw i).1.sub (hw i).2).continuousWithinAt hu).tendsto.comp htend)
  have hmV (n : ℕ) : AEStronglyMeasurable (V n) P := by
    have hg := sys.firstCrossing_aemeasurable (ht.le.trans htT) a
    have hm : AEMeasurable (fun ω => (pick n ω).val) P := by
      exact (show Measurable (fun u : ℝ => ⌈u⌉₊) by fun_prop).comp_aemeasurable
        ((aemeasurable_const.min hg).div_const (h n))
    have hf (v : ℕ) : Measurable (fun ω => (sys.particle ((v:ℝ)*h n) ω i-sys.reference ((v:ℝ)*h n) ω i) c) :=
      (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable.comp
        (((sys.adapted_particle i).measurable).sub ((sys.adapted_reference i).measurable))
    exact ((stronglyMeasurable_uncurry_of_countable (fun v => (hf v).stronglyMeasurable)).measurable.comp_aemeasurable
      (hm.prodMk aemeasurable_id)).aestronglyMeasurable
  have limV := tendstoInMeasure_of_tendsto_ae hmV hv
  have lim : TendstoInMeasure P M atTop X := by
    apply probability_limit_of_pair (by norm_num : (0:ℝ)<1) hz limV
    intro n
    filter_upwards with ω
    rw [sub_zero,one_mul]
    exact (by simpa only [sub_add_sub_cancel] using norm_add_le (M n ω-V n ω) (V n ω-X ω))
  have hC := gaussianMomentConstant_nonneg k
  apply moment_of_frequent_mesh_limit (fun x : ℝ => |x|^(k+2)) (continuous_abs.pow _)
    (fun _ => pow_nonneg (abs_nonneg _) _) lim (mul_nonneg (mul_nonneg (exp_pos _).le hC) hQ)
  have grow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop t
  apply (budget.and_eventually grow).mono
  rintro n ⟨hn,hs⟩
  let l := 2^n
  have hh : 0 < h n := div_pos ht (by positivity)
  have hlen : (l:ℝ)*h n=t := by dsimp [l,h]; push_cast; field_simp
  have step (j : ℕ) (hj : j < l) : (j:ℝ)*h n ∈ Ico 0 t := ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
    (mul_lt_mul_of_pos_right (by exact_mod_cast hj) hh).trans_eq hlen⟩
  have rel (j : ℕ) (hj : j < l) (ω : Ω) : j < (pick n ω).val ↔ (j:ℝ)*h n < S ω := by
    rw [before_crossingIndex S ht,lt_min_iff,and_iff_right (step j hj).2]
  have mask (j : ℕ) (hj : j < l) : ∃ B, MeasurableSet[sys.filtration ((j:ℝ)*h n)] B ∧
      ∀ᵐ ω ∂P, ω ∈ B ↔ j < (pick n ω).val := by
    obtain ⟨B,hB,he⟩ := sys.observable_before_crossing (step j hj).1 ((step j hj).2.trans_le htT) a
    exact ⟨B,hB,sys.continuous_paths.mono fun ω hw => (he ω hw).trans (rel j hj ω).symm⟩
  have heq (j : ℕ) (hj : j < l) :
      (fun ω => if j < (pick n ω).val then |sys.amplitudeError i ((j:ℝ)*h n) ω|^(k+2) else 0) =
      (fun ω => if (j:ℝ)*h n < S ω then |sys.amplitudeError i ((j:ℝ)*h n) ω|^(k+2) else 0) := by
    funext ω; simp only [rel j hj ω]
  have mesh := sys.predictable_prefix_moment i c k even l hh.le ((div_le_one (by positivity)).mpr hs)
    (fun j => sys.amplitudeError i ((j:ℝ)*h n)) (fun ω => (pick n ω).val)
    (fun ω => Nat.le_of_lt_succ (pick n ω).isLt) mask
    (fun j hj => sys.amplitudeError_measurable i ⟨(step j hj).1,(step j hj).2.le.trans htT⟩)
    (fun j hj => (heq j hj).symm ▸ hi _ (step j hj))
  refine ⟨mesh.1,mesh.2.trans ?_⟩
  have sumEq := sum_congr (s₁ := range l) rfl (fun j hj => congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) (heq j (Finset.mem_range.mp hj)))
  rw [sumEq,hlen]
  exact (by simpa only [mul_assoc,meshIntegral,beforeMoment] using
    mul_le_mul_of_nonneg_left hn (mul_nonneg (exp_pos _).le hC))

end SignalDiffusion
