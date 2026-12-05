module

public import SignalDiffusion.Concentration
public import RBMProof.RestartSampling

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

/-- Fixed-time Bernstein inequality for the actual reference batch average
minus its continuum convolution, simultaneously for all tags. It also applies
with a slope observable in place of the potential. -/
theorem sampling_all_labels {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (S : Coupling d N p Ω P u₀ K τ T response) (hp : 2 ≤ p) {t : ℝ} (ht : t ∈ Icc 0 T)
    (f : Space d → ℝ) (hf : Measurable f) {B V x : ℝ} (hB : 0 < B) (hV : 0 < V)
    (hx : 0 < x) (hb : ∀ z, |f z| ≤ B)
    (hv : ∀ a, (∫ y, (f (a-y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V) :
    let n := ((p-1 : ℕ) : ℝ)
    P.real {ω | ∃ i, (2*Real.sqrt (n*V*x) + 2*B*x)/n ≤
      |batchSignal S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f (S.reference t ω) i -
        meanSignal f (S.density t) (S.reference t ω i)|} ≤ (N:ℝ)*(2*Real.exp (-x)) := by
  classical
  let n := ((p-1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < p-1 by omega)
  let Q := RBMProof.densityLaw (S.density t)
  let u := S.density t
  have hu : Measurable u := S.density_measurable.comp (measurable_const.prodMk measurable_id)
  let g (z : Space d × Space d) := f (z.1-z.2) - meanSignal f u z.1
  have hm : Measurable (meanSignal f u) := by
    have h : Measurable (fun z : Space d × Space d => f (z.1-z.2)*u z.2) :=
      (hf.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable g := (hf.comp (measurable_fst.sub measurable_snd)).sub (hm.comp measurable_fst)
  have hmean (a : Space d) : (∫ y, f (a-y) ∂Q) = meanSignal f u a := by
    change (∫ y, f (a-y) ∂volume.withDensity (fun y => ENNReal.ofReal (u y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [u,meanSignal,ENNReal.toReal_ofReal (S.density_nonneg t ht _),smul_eq_mul,mul_comm]
  let h := 2*Real.sqrt (n*V*x)+2*B*x
  let row (i : Fin N) := {ω | h ≤ |∑ j ∈ S.layout.partners (S.driver.shuffle ⌊t/τ⌋₊ ω) i,
    g (S.reference t ω i,S.reference t ω j)|}
  have htRow (i : Fin N) : P.real (row i) ≤ 2*Real.exp (-x) := by
    let _ : IsProbabilityMeasure Q := (S.marginal i t ht).isProbabilityMeasure_iff.mp inferInstance
    have haux (a : Space d) := RBMProof.centered_moments Q (f := fun y => f (a-y))
      (hf.comp (measurable_const (a := a) |>.sub measurable_id)) (fun y => hb (a-y))
    simp only [hmean] at haux
    exact random_row_bernstein S hp ht i g hg (by positivity : 0 < 2*B) hV hx
      (fun a z => (haux a).1 z) (fun a => (haux a).2.1) (fun a => (haux a).2.2.trans (hv a))
  apply le_trans _ ((measureReal_iUnion_fintype_le row).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => htRow i)))
      |>.trans_eq (by simp)
  apply measureReal_mono _ (measure_ne_top P _)
  rintro ω ⟨i,hi⟩
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  let π := S.driver.shuffle ⌊t/τ⌋₊ ω
  let Y := S.reference t ω
  let v := meanSignal f u (Y i)
  have hcenter : (∑ j ∈ S.layout.partners π i, g (Y i,Y j)) =
      n*(batchSignal S.layout π f Y i - v) := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_const,RBMProof.Batches.card_partners,
      nsmul_eq_mul,batchSignal,batchMean]
    change _ = n*(n⁻¹*_ - v)
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  change h ≤ |∑ j ∈ S.layout.partners π i, g (Y i,Y j)|
  rw [hcenter,abs_mul,abs_of_pos hn,mul_comm]
  exact (div_le_iff₀ hn).mp hi

/-- A polynomial probability bound at any threshold h with the indicated
finite-size variance and range margins. The logarithm includes the cost of
taking the maximum over N labels. -/
theorem sampling_polynomial {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (S : Coupling d N p Ω P u₀ K τ T response) (hp : 2 ≤ p) (hpN : p ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : Space d → ℝ) (hf : Measurable f)
    {γ B V h : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hV : 0 < V) (hh : 0 < h)
    (hb : ∀ z, |f z| ≤ B)
    (hv : ∀ a, (∫ y, (f (a-y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V)
    (variance : 16*V*((1+γ)*Real.log N) ≤ ((p-1 : ℕ) : ℝ) * h^2)
    (range : 4*B*((1+γ)*Real.log N) ≤ ((p-1 : ℕ) : ℝ) * h) :
    P.real {ω | ∃ i, h ≤ |batchSignal S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f
      (S.reference t ω) i - meanSignal f (S.density t) (S.reference t ω i)|} ≤
      2*(N:ℝ)^(-γ) := by
  let n := ((p-1 : ℕ) : ℝ)
  let x := (1+γ)*Real.log N
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < p-1 by omega)
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hx : 0 < x := mul_pos (by linarith) (Real.log_pos hN)
  have hv' : 16*V*x ≤ n*h^2 := variance
  have hr' : 4*B*x ≤ n*h := range
  have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg hn.le hV.le) hx.le)
  have hrad : 2*Real.sqrt (n*V*x) ≤ n*h/2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_left hv' hn.le,hsq]
  have hlevel : (2*Real.sqrt (n*V*x)+2*B*x)/n ≤ h :=
    (div_le_iff₀ hn).mpr (by linarith [mul_comm n h])
  have hprob := sampling_all_labels S hp ht f hf hB hV hx hb hv
  apply le_trans _ (hprob.trans_eq ?_)
  · apply measureReal_mono _ (measure_ne_top P _)
    rintro ω ⟨i,hi⟩
    exact ⟨i,hlevel.trans hi⟩
  · have hpos := zero_lt_one.trans hN
    have hex : Real.exp (-x) = (N:ℝ)^(-γ-1) := by
      rw [Real.rpow_def_of_pos hpos]; congr 1; dsimp [x]; ring
    rw [hex, Real.rpow_sub hpos,Real.rpow_one]
    field_simp

end SignalDiffusion
