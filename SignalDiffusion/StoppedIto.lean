module

public import SignalDiffusion.Overshoot

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

def meshIntegral (f : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  (t/2^n) * ∑ j ∈ range (2^n), f ((j:ℝ)*(t/2^n))

def Coupling.beforeMoment {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₀ K : Space d → ℝ} {τ T : ℝ} (sys : Coupling d N p Ω P u₀ K τ T response)
    (i : Fin N) (a : ℝ) (q : ℕ) (r : ℝ) : ℝ :=
  ∫ ω, (if r < firstCrossing sys.particle sys.reference T a ω then |sys.amplitudeError i r ω|^q else 0) ∂P

/-- Quantitative bound at the first coarse-grid endpoint after the true
crossing. The extra term is one coarse cell times the integrable envelope;
the envelope may depend on the complete finite particle system. -/
theorem Coupling.rounded_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {t Q : ℝ} (ht : 0 < t) (htT : t ≤ T) (a : ℝ) (v : ℕ) {D : Ω → ℝ}
    (hD : Integrable D P) (hD₀ : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hamp : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 t, |sys.amplitudeError i r ω|^(k+2) ≤ D ω)
    (hQ : 0 ≤ Q) (budget : ∃ᶠ n in atTop, meshIntegral (sys.beforeMoment i a (k+2)) t n ≤ Q) :
    let S := firstCrossing sys.particle sys.reference T a
    let stop (ω : Ω) := ((crossingIndex S t ht v ω).val:ℝ)*(t/2^v)
    let Z (ω : Ω) := |(sys.particle (stop ω) ω i-sys.reference (stop ω) ω i) c|^(k+2)
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ Real.exp (gaussianMomentConstant k*t)*gaussianMomentConstant k*
      (Q + (t/2^v)*(∫ ω, D ω ∂P)) := by
  intro S stop Z
  let C := gaussianMomentConstant k
  let H := t/(2:ℝ)^v
  have hC : 0 ≤ C := gaussianMomentConstant_nonneg k
  have hH : 0 < H := div_pos ht (by positivity)
  let pick := crossingIndex S t ht v
  have lim := sys.random_grid_displacement i c ht htT v pick
  let g (x:ℝ) := |x|^(k+2)
  have hInt : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg_of_ae hD₀
  apply moment_of_frequent_mesh_limit g (continuous_abs.pow _) (fun _ => pow_nonneg (abs_nonneg _) _) lim
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC) (add_nonneg hQ (mul_nonneg hH.le hInt)))
  have grow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp (tendsto_add_atTop_nat v)
  have shifted : ∃ᶠ n in atTop, meshIntegral (sys.beforeMoment i a (k+2)) t (n+v) ≤ Q := by
    apply frequently_atTop.mpr
    intro m
    obtain ⟨b,hb,hb'⟩ := frequently_atTop.mp budget (m+v)
    exact ⟨b-v,by omega,by simpa only [Nat.sub_add_cancel (by omega : v ≤ b)] using hb'⟩
  apply (shifted.and_eventually (grow.eventually_ge_atTop t)).mono
  rintro n ⟨hn,hn'⟩
  let l := 2^(n+v)
  let h := t/(2:ℝ)^(n+v)
  let J (ω : Ω) := 2^n*(pick ω).val
  let U (ω : Ω) := (crossingIndex S t ht (n+v) ω).val
  let A (j : ℕ) := sys.amplitudeError i ((j:ℝ)*h)
  let f (j : ℕ) (ω : Ω) := |A j ω|^(k+2)
  have hh : 0 < h := div_pos ht (by positivity)
  have hlen : (l:ℝ)*h = t := by dsimp [l,h]; push_cast; field_simp
  have hco : (2:ℝ)^n*h = H := by dsimp [h,H]; rw [pow_add]; field_simp
  have hjt (j : ℕ) (hj : j < l) : (j:ℝ)*h < t := by
    rw [← hlen]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) hh
  have hr₀ (j : ℕ) : 0 ≤ (j:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hJ (ω : Ω) : J ω ≤ l := by
    dsimp [J,l]; rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (pick ω).isLt)
  have hU (ω : Ω) : U ω ≤ l := Nat.le_of_lt_succ (crossingIndex S t ht (n+v) ω).isLt
  have hrel j (hj : j < l) (ω : Ω) : j < U ω ↔ (j:ℝ)*h < S ω := by
    rw [before_crossingIndex S ht,lt_min_iff,and_iff_right (hjt j hj)]
  have seenJ := sys.observable_rounded_step ht htT a v n
  have seenU (j : ℕ) (hj : j < l) : ∃ B, MeasurableSet[sys.filtration ((j:ℝ)*h)] B ∧
      ∀ᵐ ω ∂P, (ω ∈ B ↔ j < U ω) := by
    obtain ⟨B,hB,he⟩ := sys.observable_before_crossing (hr₀ j) ((hjt j hj).trans_le htT) a
    exact ⟨B,hB,sys.continuous_paths.mono fun ω hw => (he ω hw).trans (hrel j hj ω).symm⟩
  have hm j (hj : j < l) := sys.amplitudeError_measurable i ⟨hr₀ j,(hjt j hj).le.trans htT⟩
  have hbd : ∀ᵐ ω ∂P, ∀ j < l, f j ω ≤ D ω := hamp.mono fun ω hw j hj => hw _ ⟨hr₀ j,(hjt j hj).le⟩
  have hi {M : Ω → ℕ} (seen : ∀ j < l, ∃ B, MeasurableSet[sys.filtration ((j:ℝ)*h)] B ∧
      ∀ᵐ ω ∂P, (ω ∈ B ↔ j < M ω)) (j : ℕ) (hj : j < l) :
      Integrable (fun ω => if j < M ω then f j ω else 0) P := by
    obtain ⟨B,hB,he⟩ := seen j hj
    exact masked_power_integrable (sys.filtration.le _ _ hB) ((hm j hj).mono (sys.filtration.le _) le_rfl)
      _ he _ hD (hbd.mono fun ω hw => hw j hj)
  have over := expected_prefix_overshoot l (2^n) hJ hU
    (fun ω => crossing_index_overshoot S ht ω (firstCrossing_bounds _ _ (ht.le.trans htT) ω).1 n v)
    hD hD₀ (fun j _ ω => pow_nonneg (abs_nonneg (A j ω)) _) hbd (hi seenJ) (hi seenU)
  have mesh := sys.predictable_prefix_moment i c k even l hh.le ((div_le_one (by positivity)).mpr hn')
    A J hJ seenJ hm (hi seenJ)
  refine ⟨mesh.1,mesh.2.trans ?_⟩
  have he : (∑ j ∈ range l, ∫ ω, (if j < U ω then f j ω else 0) ∂P) =
      ∑ j ∈ range l, sys.beforeMoment i a (k+2) ((j:ℝ)*h) := by
    apply sum_congr rfl
    intro j hj
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hrel j (Finset.mem_range.mp hj) ω,f,A,S])
  rw [he] at over
  have hhcost := mul_le_mul_of_nonneg_left over hh.le
  rw [mul_add,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_comm h ((2:ℝ)^n),hco] at hhcost
  have cost := hhcost.trans (add_le_add_left hn _)
  rw [hlen]
  change Real.exp (C*t)*(C*h)*_ ≤ Real.exp (C*t)*C*_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left cost (mul_nonneg (Real.exp_pos (C*t)).le hC)

/-- Even moment of the actual continuously stopped SDE displacement. The
auxiliary envelope is used only at fixed particle number and disappears
from the estimate when the coarse observation grid is refined. -/
theorem Coupling.stopped_ito_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (c : Fin d) (k : ℕ) (even : Even (k+2))
    {t Q : ℝ} (ht : 0 < t) (htT : t ≤ T) (a : ℝ) {D : Ω → ℝ}
    (hD : Integrable D P) (hD₀ : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hamp : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 t, |sys.amplitudeError i r ω|^(k+2) ≤ D ω)
    (hQ : 0 ≤ Q) (budget : ∃ᶠ n in atTop, meshIntegral (sys.beforeMoment i a (k+2)) t n ≤ Q) :
    let S := firstCrossing sys.particle sys.reference T a
    let Z (ω : Ω) := |(sys.particle (min t (S ω)) ω i-sys.reference (min t (S ω)) ω i) c|^(k+2)
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ Real.exp (gaussianMomentConstant k*t)*gaussianMomentConstant k*Q := by
  intro S Z
  let V (v : ℕ) (ω : Ω) := ((crossingIndex S t ht v ω).val:ℝ)*(t/2^v)
  let F (v : ℕ) (ω : Ω) := |(sys.particle (V v ω) ω i-sys.reference (V v ω) ω i) c|^(k+2)
  let C := Real.exp (gaussianMomentConstant k*t)*gaussianMomentConstant k
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (gaussianMomentConstant_nonneg k)
  have hr (v : ℕ) := sys.rounded_moment i c k even ht htT a v hD hD₀ hamp hQ budget
  have conv : ∀ᵐ ω ∂P, Tendsto (fun v => F v ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [sys.continuous_paths] with ω hw
    have hS := firstCrossing_bounds (a := a) sys.particle sys.reference (ht.le.trans htT) ω
    have hu : min t (S ω) ∈ Icc 0 T := ⟨le_min ht.le hS.1,(min_le_left ..).trans htT⟩
    have hm (v : ℕ) : V v ω ∈ Icc 0 T := by
      let j := crossingIndex S t ht v ω
      have hj : (j.val:ℝ) ≤ (2:ℝ)^v := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.le (by positivity)),?_⟩
      apply le_trans _ htT
      change (j.val:ℝ)*(t/2^v) ≤ t
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hj ht.le]
    have hV := tendsto_nhdsWithin_iff.mpr ⟨rounded_crossing_limit S ht ω hS.1,Eventually.of_forall hm⟩
    have he := ((hw i).1.sub (hw i).2).continuousWithinAt hu
    have hp := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp (he.tendsto.comp hV)
    exact (continuous_abs.continuousAt.tendsto.comp hp).pow _
  have hm := tendstoInMeasure_of_tendsto_ae (f := F) (fun v => (hr v).1.aestronglyMeasurable) conv
  have hstep : Tendsto (fun v : ℕ => t/(2:ℝ)^v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl : Tendsto (fun v : ℕ => C*(Q+t/2^v*(∫ ω, D ω ∂P))) atTop (𝓝 (C*Q)) := by
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := Q)).add
      (hstep.mul_const (∫ ω, D ω ∂P)))
  have posF v ω : 0 ≤ F v ω := pow_nonneg (abs_nonneg _) _
  have posZ ω : 0 ≤ Z ω := pow_nonneg (abs_nonneg _) _
  have aux (b : ℝ) (hb : C*Q < b) : Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ b := by
    have h := moment_of_mesh_limit (Y := F) abs continuous_abs abs_nonneg hm
      ((mul_nonneg hC hQ).trans hb.le) (by
        filter_upwards [hl.eventually_lt_const hb] with v hv
        simpa only [Function.comp_def,abs_of_nonneg (posF v _)] using
          And.intro (hr v).1 ((hr v).2.trans hv.le))
    simpa only [Function.comp_def,abs_of_nonneg (posZ _)] using h
  exact ⟨(aux (C*Q+1) (by linarith)).1,le_of_forall_gt_imp_ge_of_dense fun b hb => (aux b hb).2⟩

end SignalDiffusion
