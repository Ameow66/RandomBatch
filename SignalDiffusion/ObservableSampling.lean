module

public import SignalDiffusion.Concentration
public import RBMProof.RestartSampling
public import RBMProof.BlockIteration

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space Batches densityLaw)

def rowDeviation {N p d : ℕ} (b : Batches N p) (shuffle : Equiv.Perm (Fin N))
    (f : Space d × Space d → ℝ) (Y : Fin N → Space d) (Q : Measure (Space d)) (i : Fin N) : ℝ :=
  batchMean b shuffle i (fun j => f (Y i,Y j)) - ∫ y, f (Y i,y) ∂Q

theorem observable_bernstein {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (S : Coupling d N p Ω P u₀ K τ T response) (hp : 2 ≤ p) (hpN : p ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (f : Space d × Space d → ℝ) (hf : Measurable f) {B V x : ℝ} (hB : 0 < B) (hV : 0 < V)
    (hx : 0 < x) (hb : ∀ z, |f z| ≤ B)
    (hv : ∀ a, (∫ y, (f (a,y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V) :
    let n := ((p-1 : ℕ) : ℝ)
    P.real {ω | ∃ i, (2*Real.sqrt (n*V*x) + 2*B*x)/n ≤
      |rowDeviation S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f (S.reference t ω) (densityLaw (S.density t)) i|} ≤ (N:ℝ)*(2*Real.exp (-x)) := by
  classical
  let n := ((p-1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < p-1 by omega)
  let Q := RBMProof.densityLaw (S.density t)
  let _ : IsProbabilityMeasure Q := (S.marginal ⟨0,by omega⟩ t ht).isProbabilityMeasure_iff.mp inferInstance
  let mean (x : Space d) := ∫ y, f (x,y) ∂Q
  let g (z : Space d × Space d) := f z - mean z.1
  have hm : Measurable mean := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable g := hf.sub (hm.comp measurable_fst)
  let h := 2*Real.sqrt (n*V*x)+2*B*x
  let row (i : Fin N) := {ω | h ≤ |∑ j ∈ S.layout.partners (S.driver.shuffle ⌊t/τ⌋₊ ω) i,
    g (S.reference t ω i,S.reference t ω j)|}
  have htRow (i : Fin N) : P.real (row i) ≤ 2*Real.exp (-x) := by
    have haux (a : Space d) := RBMProof.centered_moments Q (f := fun y => f (a,y))
      (hf.comp (measurable_const (a := a) |>.prodMk measurable_id)) (fun y => hb (a,y))
    exact random_row_bernstein S hp ht i g hg (by positivity : 0 < 2*B) hV hx
      (fun a z => (haux a).1 z) (fun a => (haux a).2.1) (fun a => (haux a).2.2.trans (hv a))
  apply le_trans _ ((measureReal_iUnion_fintype_le row).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => htRow i)))
      |>.trans_eq (by simp)
  apply measureReal_mono _ (measure_ne_top P _)
  rintro ω ⟨i,hi⟩
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  let sh := S.driver.shuffle ⌊t/τ⌋₊ ω
  let Y := S.reference t ω
  let v := mean (Y i)
  have hcenter : (∑ j ∈ S.layout.partners sh i, g (Y i,Y j)) =
      n*rowDeviation S.layout sh f Y Q i := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_const,RBMProof.Batches.card_partners,
      nsmul_eq_mul,rowDeviation,batchMean]
    change _ = n*(n⁻¹*_ - v)
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  change h ≤ |∑ j ∈ S.layout.partners sh i, g (Y i,Y j)|
  rw [hcenter,abs_mul,abs_of_pos hn,mul_comm]
  exact (div_le_iff₀ hn).mp hi

theorem observable_polynomial {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (S : Coupling d N p Ω P u₀ K τ T response) (hp : 2 ≤ p) (hpN : p ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : Space d × Space d → ℝ) (hf : Measurable f)
    {γ B V h : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hV : 0 < V) (hh : 0 < h)
    (hb : ∀ z, |f z| ≤ B)
    (hv : ∀ a, (∫ y, (f (a,y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V)
    (variance : 16*V*((1+γ)*Real.log N) ≤ ((p-1 : ℕ) : ℝ) * h^2)
    (range : 4*B*((1+γ)*Real.log N) ≤ ((p-1 : ℕ) : ℝ) * h) :
    P.real {ω | ∃ i, h ≤ |rowDeviation S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f (S.reference t ω) (densityLaw (S.density t)) i|} ≤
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
  have hprob := observable_bernstein S hp hpN ht f hf hB hV hx hb hv
  apply le_trans _ (hprob.trans_eq ?_)
  · apply measureReal_mono _ (measure_ne_top P _)
    rintro ω ⟨i,hi⟩
    exact ⟨i,hlevel.trans hi⟩
  · have hpos := zero_lt_one.trans hN
    have hex : Real.exp (-x) = (N:ℝ)^(-γ-1) := by
      rw [Real.rpow_def_of_pos hpos]; congr 1; dsimp [x]; ring
    rw [hex, Real.rpow_sub hpos,Real.rpow_one]
    field_simp

theorem observable_sampling_rate {ρ b v θ γ c B₀ V₀ : ℝ} (h₁ : v+2*θ < ρ) (h₂ : b+θ < ρ)
    (hγ : 0 < γ) (hc : 0 < c) (hB : 0 < B₀) (hV : 0 < V₀) :
    ∀ᶠ N : ℕ in atTop, ∀ {d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
      {response : ℝ → ℝ}
      (S : Coupling d N p Ω P u₀ K τ T response) (_ : 2 ≤ p) (_ : p ≤ N)
      (_ : c*(N:ℝ)^ρ ≤ ((p-1 : ℕ) : ℝ)) {t : ℝ} (_ : t ∈ Icc 0 T)
      (f : Space d × Space d → ℝ) (_ : Measurable f),
      let l := log (exp 1*(N:ℝ))
      (∀ z, |f z| ≤ B₀*l*(N:ℝ)^b) →
      (∀ a, (∫ y, (f (a,y))^2 ∂RBMProof.densityLaw (S.density t)) ≤ V₀*l*(N:ℝ)^v) →
      P.real {ω | ∃ i, (N:ℝ)^(-θ) ≤ |rowDeviation S.layout (S.driver.shuffle ⌊t/τ⌋₊ ω) f (S.reference t ω) (densityLaw (S.density t)) i|} ≤
        2*(N:ℝ)^(-γ) := by
  have one (A q z : ℝ) (hA : 0 < A) (hq : q+z < ρ) :
      ∀ᶠ N : ℕ in atTop, A*(log (exp 1*(N:ℝ)))^2 * (N:ℝ)^q ≤ c*(N:ℝ)^ρ * (N:ℝ)^(-z) := by
    have h := RBMProof.eventual_polylog_threshold (a := -(ρ-z)) (q := -q)
      (by linarith) 2 (A/c) (div_pos hA hc)
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N h hN
    have hpos : (0:ℝ) < N := by exact_mod_cast hN
    rw [neg_neg,neg_neg,rpow_two] at h
    rw [mul_assoc c,← rpow_add hpos,← div_le_iff₀' hc]
    convert h.le using 1; ring
  have hv := one (16*V₀*(1+γ)) v (2*θ) (by positivity) h₁
  have hb := one (4*B₀*(1+γ)) b θ (by positivity) h₂
  filter_upwards [hv,hb,eventually_gt_atTop (1:ℕ)] with N hvN hbN hN
  intro d p Ω _ P _ u₀ K τ T response S hp hpN hn t ht f hf _ hbf hvf
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  let l := log (exp 1*(N:ℝ))
  have hl : l = 1+log (N:ℝ) := by dsimp [l]; rw [log_mul (exp_pos _).ne' hpos.ne', log_exp]
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hl' : 0 < l := by linarith
  apply observable_polynomial S hp hpN ht f hf hγ (h := (N:ℝ)^(-θ)) (B := B₀*l*(N:ℝ)^b) (V := V₀*l*(N:ℝ)^v)
    (by positivity) (by positivity) (by positivity) hbf hvf
  · have he : ((N:ℝ)^(-θ))^2 = (N:ℝ)^(-(2*θ)) := by
      rw [← rpow_natCast _ 2, ← rpow_mul hpos.le]; congr 1; push_cast; ring
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (rpow_nonneg hpos.le _))
    apply le_trans _ hvN
    change 16*(V₀*l*(N:ℝ)^v)*((1+γ)*log (N:ℝ)) ≤ 16*V₀*(1+γ)*l^2*(N:ℝ)^v
    have := mul_le_mul_of_nonneg_left (show log (N:ℝ) ≤ l by linarith)
      (show 0 ≤ 16*(V₀*l*(N:ℝ)^v)*(1+γ) by positivity)
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_right hn (rpow_nonneg hpos.le _))
    apply le_trans _ hbN
    change 4*(B₀*l*(N:ℝ)^b)*((1+γ)*log (N:ℝ)) ≤ 4*B₀*(1+γ)*l^2*(N:ℝ)^b
    have := mul_le_mul_of_nonneg_left (show log (N:ℝ) ≤ l by linarith)
      (show 0 ≤ 4*(B₀*l*(N:ℝ)^b)*(1+γ) by positivity)
    linarith

end SignalDiffusion
