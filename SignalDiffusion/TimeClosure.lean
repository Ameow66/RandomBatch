module

public import SignalDiffusion.JointMoment
public import SignalDiffusion.MomentGronwall

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Left sums of a function bounded by a continuous increasing function are
bounded by the integral of the latter, with no error from the time grid. -/
theorem meshIntegral_le_majorant {f G : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hG : Continuous G) (monoG : Monotone G) (hf : ∀ r ∈ Icc 0 t, f r ≤ G r) :
    meshIntegral f t n ≤ ∫ r in (0:ℝ)..t, G r := by
  let h := t/(2:ℝ)^n
  let step (j : ℕ) := (j:ℝ)*h
  have hh : 0 < h := div_pos ht (by positivity)
  have hs : Monotone step := fun j k hjk => mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hh.le
  have h₀ : step 0 = 0 := by simp [step]
  have hlen : step (2^n) = t := by dsimp [step,h]; push_cast; field_simp
  have eq := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := step) (n := 2^n)
    (fun j _ => hG.intervalIntegrable (step j) (step (j+1)))
  rw [h₀,hlen] at eq
  rw [← eq,meshIntegral,mul_sum]
  apply sum_le_sum
  intro j hj
  have hstep : step j ∈ Icc 0 t := ⟨h₀ ▸ hs (Nat.zero_le j),hlen ▸ hs (Finset.mem_range.mp hj).le⟩
  have hI := intervalIntegral.integral_mono_on (μ := volume) (hs j.le_succ)
    (intervalIntegrable_const (c := f (step j))) (hG.intervalIntegrable (step j) (step (j+1)))
    (fun r hr => (hf _ hstep).trans (monoG hr.1))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  have he : step (j+1)-step j=h := by dsimp [step]; push_cast; ring
  rw [he] at hI
  exact hI

theorem sum_meshIntegral {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ∑ i, meshIntegral (f i) t n = meshIntegral (fun r => ∑ i, f i r) t n := by
  simp only [meshIntegral,← mul_sum]; congr 1; exact sum_comm

/-- Closing the stochastic estimate at fixed particle number. B multiplies
the current sum of displacement moments. R bounds the total source from
sampling and exceptional events. Neither is multiplied by the batch count. -/
theorem Coupling.localized_time_closure {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (m : ℕ) {a B R : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hi : ∀ i r, r ∈ Ico 0 T → Integrable (fun ω => if r < firstCrossing sys.particle sys.reference T a ω
      then |sys.amplitudeError i r ω|^(2*m+2) else 0) P)
    (source : ∀ r ∈ Icc 0 T, ∑ i, sys.beforeMoment i a (2*m+2) r ≤ B*sys.stoppedMomentSum a (2*m+2) r+R) :
    let C := 1+(d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*T)*gaussianMomentConstant (2*m))
    sys.stoppedMomentSum a (2*m+2) T ≤ 2*(C*T*R)*Real.exp (2*(C*(B+1))*T) := by
  intro C
  let q := 2*m+2
  let F := sys.stoppedMomentSum a q
  let L := C*(B+1)
  have hc := gaussianMomentConstant_nonneg (2*m)
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := mul_pos hC (by linarith)
  have hp (r : ℝ) : 0 ≤ F r := sum_nonneg fun i _ => integral_nonneg fun ω => pow_nonneg (norm_nonneg _) _
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) : F r ≤ (N:ℝ)*a^q := by
    apply (sum_le_sum (g := fun _ : Fin N => a^q) ?_).trans_eq (by simp)
    intro i _
    apply (integral_mono_ae (sys.stopped_moment_integrable hr ha i _) (integrable_const (a^q)) ?_).trans_eq (by simp)
    filter_upwards [sys.continuous_paths,sys.initial] with ω hw h₀
    exact pow_le_pow_left₀ (norm_nonneg _) (displacement_at_stop_le hr ha hw (fun i => (h₀ i).1.trans (h₀ i).2.symm) i) _
  apply moment_gronwall_comparison hT.le (mul_nonneg (mul_nonneg hC.le hT.le) hR) hL (fun r _ => hp r) hb _ T ⟨hT.le,le_rfl⟩
  intro t ht S hS hs
  by_cases hz : t = 0
  · subst t
    have he : F 0 = 0 := by
      apply sum_eq_zero
      intro i _
      apply integral_eq_zero_of_ae
      filter_upwards [sys.initial] with ω hw
      have h₀ := (firstCrossing_bounds (a := a) sys.particle sys.reference hT.le ω).1
      simp [min_eq_left h₀,(hw i).1,(hw i).2,q]
    simp only [he,intervalIntegral.integral_same,mul_zero,add_zero]
    positivity
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  let G (r : ℝ) := S*Real.exp (2*L*r)
  let H (r : ℝ) := B*G r+R
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hH : Continuous H := (continuous_const.mul hG).add continuous_const
  have hm : Monotone H := fun x y hxy =>
    add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 2*L))) hS) hB) R
  have htop : F t ≤ (d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*t)*gaussianMomentConstant (2*m))*
      (∫ r in (0:ℝ)..t, H r) :=
    sys.localized_stopped_sum m ht' ht.2 ha (fun i r hr => hi i r ⟨hr.1,hr.2.trans_le ht.2⟩)
      (Eventually.of_forall (fun n => by
      rw [sum_meshIntegral]
      exact meshIntegral_le_majorant ht' n hH hm (fun r hr =>
        (source r ⟨hr.1,hr.2.trans ht.2⟩).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hs r hr) hB) R)))).frequently
  have hI : 0 ≤ ∫ r in (0:ℝ)..t, G r := intervalIntegral.integral_nonneg ht.1 (fun _ _ => mul_nonneg hS (Real.exp_pos _).le)
  have he : (∫ r in (0:ℝ)..t, H r) = B*(∫ r in (0:ℝ)..t, G r)+t*R := by
    change (∫ r in (0:ℝ)..t, B*G r+R) = _
    rw [intervalIntegral.integral_add (f := fun r => B*G r) (g := fun _ => R)
      ((continuous_const.mul hG).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hM : (d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*t)*gaussianMomentConstant (2*m)) ≤ C := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    gcongr
    exact ht.2
  rw [he] at htop
  apply htop.trans
  apply (mul_le_mul_of_nonneg_right hM (add_nonneg (mul_nonneg hB hI) (mul_nonneg ht.1 hR))).trans
  change _ ≤ C*T*R+(C*(B+1))*(∫ r in (0:ℝ)..t, G r)
  nlinarith only [mul_nonneg hC.le hI,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hR) hC.le]

theorem Coupling.time_closure {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (m : ℕ) {a B R : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (env : ∀ i, ∃ D : Ω → ℝ, Integrable D P ∧ (∀ᵐ ω ∂P, 0 ≤ D ω) ∧
      ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, |sys.amplitudeError i r ω|^(2*m+2) ≤ D ω)
    (source : ∀ r ∈ Icc 0 T, ∑ i, sys.beforeMoment i a (2*m+2) r ≤ B*sys.stoppedMomentSum a (2*m+2) r+R) :
    let C := 1+(d:ℝ)^(m+1)*(Real.exp (gaussianMomentConstant (2*m)*T)*gaussianMomentConstant (2*m))
    sys.stoppedMomentSum a (2*m+2) T ≤ 2*(C*T*R)*Real.exp (2*(C*(B+1))*T) := by
  apply sys.localized_time_closure m hT ha hB hR _ source
  intro i r hr
  obtain ⟨D,hint,_,hb⟩ := env i
  exact sys.before_integrable_of_envelope i a _ hr hint (hb.mono fun ω hw => hw r ⟨hr.1,hr.2.le⟩)

end SignalDiffusion
