module

public import SignalDiffusion.MollifiedPotential

@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset Filter
open scoped Topology
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space Mollifier BoundedDensity densityLaw)

theorem capped_mean_signal {d : ℕ} (hd : 1 ≤ d) {b D A : ℝ} (hb : 0 ≤ b) (hb' : b < d)
    (hD : 0 ≤ D) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {u : Space d → ℝ}, BoundedDensity u D → ∀ x,
      meanSignal (fun z => A*(1+cappedInverse ε b z)) u x ≤ B := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨B,hB,h⟩ := density_power_envelopes hd hb hb' hD
  refine ⟨A*B,mul_pos hA hB,fun {ε} hε {u} hu x => ?_⟩
  obtain ⟨hi,he⟩ := h hu x
  have hdom : ∀ᵐ y ∂volume, A*(1+cappedInverse ε b (x-y))*u y ≤ A*(u y*(1+‖x-y‖^(-b))) := by
    filter_upwards [volume.ae_ne x] with y hy
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hcap : cappedInverse ε b (x-y) ≤ ‖x-y‖^(-b) :=
      rpow_le_rpow_of_nonpos hr (le_max_right ..) (neg_nonpos.mpr hb)
    have h' := mul_le_mul_of_nonneg_left hcap (mul_nonneg hA.le (hu.nonneg y))
    linarith only [h']
  have hh := integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg
    (mul_nonneg hA.le (add_nonneg zero_le_one (cappedInverse_bound hε hb (x-y)).1)) (hu.nonneg y)) (hi.const_mul A) hdom
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left he hA.le)

/-- Take a positive slack in the raw power bound and in the integrable
density test. All four Bernstein inequalities remain strict. -/
theorem singular_exponents {d : ℕ} (hd : 2 ≤ d) {ρ β α : ℝ} (hβ : 0 < β)
    (window : RateWindow d ρ β α) :
    ∃ θ s : ℝ, max α β < θ ∧ 0 < s ∧ s < 1/2 ∧
      let a := (d:ℝ)-2+s
      let b := (d:ℝ)-s
      max (2*a-b) 0*β+2*θ < ρ ∧ a*β+θ < ρ ∧
      max (2*(a+1)-b) 0*β < ρ ∧ (a+1)*β < ρ := by
  obtain ⟨θ,hlo,hv,hb,hl⟩ := sampling_exponents window
  let a (s : ℝ) := (d:ℝ)-2+s
  let b (s : ℝ) := (d:ℝ)-s
  have hdim : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hvar : max (2*a 0-b 0) 0*β+2*θ < ρ := by
    simpa only [a,b,add_zero,sub_zero,show 2*((d:ℝ)-2)-d=d-4 by ring] using hv
  have hvL : max (2*(a 0+1)-b 0) 0*β < ρ := by
    have he : 2*(a 0+1)-b 0=d-2 := by dsimp [a,b]; ring
    rw [he,max_eq_left (by linarith)]
    nlinarith
  have near (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 < ρ) : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < ρ :=
    (hf.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  have h₁ := near (fun s => max (2*a s-b s) 0*β+2*θ) (by dsimp [a,b]; fun_prop) hvar
  have h₂ := near (fun s => a s*β+θ) (by dsimp [a]; fun_prop) (by simpa [a] using hb)
  have h₃ := near (fun s => max (2*(a s+1)-b s) 0*β) (by dsimp [a,b]; fun_prop) hvL
  have h₄ := near (fun s => (a s+1)*β) (by dsimp [a]; fun_prop) (by
    have he : a 0+1=d-1 := by dsimp [a]; ring
    rwa [he])
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1/2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs⟩ := (((((hpos.and hsmall).and h₁).and h₂).and h₃).and h₄).exists
  exact ⟨θ,s,hlo,hs.1.1.1.1.1,hs.1.1.1.1.2,hs.1.1.1.2,hs.1.1.2,hs.1.2,hs.2⟩

private theorem row_eq_batch {d N p : ℕ} (b : RBMProof.Batches N p) (perm : Equiv.Perm (Fin N))
    (slope : Space d → ℝ) (Y : Fin N → Space d) (i : Fin N) :
    ∑ j, rowWeight b perm slope Y i j = batchSignal b perm slope Y i := by
  simpa only [mul_one,batchSignal] using rowWeight_apply b perm slope Y i (fun _ => 1)

/-- Combine the two fixed-time Bernstein tails. The first is a centered
potential sample; the second bounds a positive slope row through its mean. -/
theorem Coupling.rows_of_tails {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T δ M V : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (slope : Space d → ℝ)
    (mean : ∀ r ∈ Icc 0 T, ∀ x, meanSignal slope (sys.density r) x ≤ M)
    (signalTail : ∀ r ∈ Icc 0 T, P.real {ω | ∃ i, δ ≤ |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) K
      (sys.reference r ω) i - meanSignal K (sys.density r) (sys.reference r ω i)|} ≤ V)
    (slopeTail : ∀ r ∈ Icc 0 T, P.real {ω | ∃ i, 1 ≤ |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) slope
      (sys.reference r ω) i - meanSignal slope (sys.density r) (sys.reference r ω i)|} ≤ V) :
    sys.referenceRows slope (M+1) δ (V+V) := by
  intro r hr
  let U (f : Space d → ℝ) (h : ℝ) := {ω | ∃ i, h ≤ |batchSignal sys.layout
    (sys.driver.shuffle ⌊r/τ⌋₊ ω) f (sys.reference r ω) i-meanSignal f (sys.density r) (sys.reference r ω i)|}
  refine ⟨U K δ ∪ U slope 1,(measureReal_union_le ..).trans (add_le_add (signalTail _ hr) (slopeTail _ hr)),?_,?_⟩
  · intro ω hw i
    rw [row_eq_batch]
    have h := not_or.mp hw
    have hlt : |batchSignal sys.layout (sys.driver.shuffle ⌊r/τ⌋₊ ω) slope (sys.reference r ω) i -
        meanSignal slope (sys.density r) (sys.reference r ω i)| < 1 :=
      lt_of_not_ge (fun hh => h.2 ⟨i,hh⟩)
    linarith [(abs_lt.mp hlt).2,mean r hr (sys.reference r ω i)]
  · intro ω hw i
    exact (lt_of_not_ge (fun h => hw (Or.inl ⟨i,h⟩))).le

end SignalDiffusion
