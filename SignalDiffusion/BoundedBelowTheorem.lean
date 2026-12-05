module

public import SignalDiffusion.SingularRows
public import SignalDiffusion.Kernels
public import SignalDiffusion.Screened

@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier BoundedDensity densityLaw)

/-- The complete bounded-below singular-potential branch of Theorem 2.1.
The inputs concern the raw kernel and the coupled particle model. The row
estimates and stopped moments are both derived inside the proof. -/
theorem newtonian_reference_rows {response : ℝ → ℝ} {d : ℕ} (hd : 2 ≤ d) (u₀ : Space d → ℝ)
    {K : Space d → ℝ} (j : Mollifier d) {ρ β α T : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (win : RateWindow d ρ β α) (hk : NewtonianEnvelope K) :
    ∃ θ M : ℝ, 0 < θ ∧ max α β < θ ∧ 0 ≤ M ∧ (∀ z, -M ≤ K z) ∧
      ReferenceRowCriterion u₀ K j ρ β θ T response := by
  obtain ⟨θ,s,hθ,hs,hs',hex⟩ := singular_exponents hd hβ win
  let a := (d:ℝ)-2+s
  let b := (d:ℝ)-s
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have had : a < d := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbd : b < d := by dsimp [b]; linarith
  have hla : 0 ≤ a+1 := by linarith
  have hld : a+1 < d := by dsimp [a]; linarith
  have hd₁ : 1 ≤ d := by omega
  obtain ⟨C,hC,hm,hl,hr⟩ := hk.power_bounds hs
  have hopen : IsOpen {z : Space d | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hdiff (z : Space d) (hz : z ≠ 0) : DifferentiableAt ℝ K z :=
    (hk.1.differentiableOn (by norm_num) z hz).differentiableAt (hopen.mem_nhds hz)
  obtain ⟨B,hB,henv⟩ := mollified_power_envelopes (a := a) hd₁ ha had hC j hm hdiff
    (fun z hz => (hr z hz).1) (fun z hz => (hr z hz).2)
  refine ⟨θ,C,hα.trans ((le_max_left α β).trans_lt hθ),hθ,hC.le,hl,?_⟩
  intro c D γ hc hγ
  let M := max 0 D
  have hM : 0 ≤ M := le_max_left ..
  obtain ⟨V,hV,hvar⟩ := density_capped_variance (a := a) hd₁ ha hb hbd hM hB
  obtain ⟨W,hW,hvarL⟩ := density_capped_variance (a := a+1) hd₁ hla hb hbd hM hB
  obtain ⟨A,hA,hmean⟩ := capped_mean_signal hd₁ hla hld hM hB
  have rate := sampling_rate (θ := θ) (v := max (2*a-b) 0*β) (b := a*β)
    hex.1 hex.2.1 hγ hc (by positivity : 0 < 2*B) hV
  have rateL := sampling_rate (θ := 0) (v := max (2*(a+1)-b) 0*β) (b := (a+1)*β)
    (by simpa using hex.2.2.1) (by simpa using hex.2.2.2) hγ hc (by positivity : 0 < 2*B) hW
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (rate.and rateL)
  refine ⟨A+1,4,by positivity,by norm_num,N₀,?_⟩
  intro N p hN hp hpN _ hbatch τ _ Ω _ P _ sys hu
  let ε := (N:ℝ)^(-β)
  let f := mollify j K ε
  let slope (z : Space d) := B*(1+cappedInverse ε (a+1) z)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : (0:ℝ) < N := zero_lt_one.trans_le hN₁
  have hε : 0 < ε := rpow_pos_of_pos hpos _
  have hε₁ : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hβ.le)
  have hslope z : 0 ≤ slope z := mul_nonneg hB.le (add_nonneg zero_le_one (cappedInverse_bound hε hla z).1)
  have hf z : |f z| ≤ B*(1+cappedInverse ε a z) := (henv hε hε₁ z 0 (by simp; positivity)).1
  have hsbound z : |slope z| ≤ B*(1+cappedInverse ε (a+1) z) := (abs_of_nonneg (hslope z)).le
  have hmL : Measurable slope := by dsimp [slope,cappedInverse]; fun_prop
  refine ⟨slope,hslope,(fun z => by simp [slope,cappedInverse]),fun z h hh => (henv hε hε₁ z h hh).2,?_⟩
  have hdens (r : ℝ) (ht : r ∈ Icc 0 T) : BoundedDensity (sys.density r) M :=
    ⟨sys.density_measurable.comp (measurable_const.prodMk measurable_id),sys.density_nonneg r ht,
      sys.density_mass r ht,(hu r ht).mono fun _ hz => hz.trans (le_max_right ..)⟩
  have hscale (e : ℝ) : ε^(-e) = (N:ℝ)^(e*β) := by
    rw [show ε = (N:ℝ)^(-β) from rfl,← rpow_mul hpos.le]; congr 1; ring
  let logN := Real.log (Real.exp 1*(N:ℝ))
  have hlog : 1 ≤ logN := by
    dsimp [logN]; rw [Real.log_mul (exp_pos _).ne' hpos.ne',Real.log_exp]
    linarith [Real.log_nonneg hN₁]
  have range {g : Space d → ℝ} {e : ℝ} (he : 0 ≤ e)
      (hg : ∀ z, |g z| ≤ B*(1+cappedInverse ε e z)) (z : Space d) :
      |g z| ≤ (2*B)*logN*(N:ℝ)^(e*β) := by
    have hcap := (cappedInverse_bound hε he z).2
    have hone := one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (neg_nonpos.mpr he)
    rw [← hscale]
    apply (hg z).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : 0 ≤ 2*B) hlog) (rpow_pos_of_pos hε _).le)
    nlinarith only [mul_le_mul_of_nonneg_left hcap hB.le,mul_le_mul_of_nonneg_left hone hB.le]
  have variance {g : Space d → ℝ} {e V₀ : ℝ} (hV₀ : 0 < V₀)
      (hg : ∀ r ∈ Icc 0 T, ∀ x, (∫ y, (g (x-y))^2 ∂densityLaw (sys.density r)) ≤ V₀*ε^(-e))
      (r : ℝ) (ht : r ∈ Icc 0 T) (x : Space d) :
      (∫ y, (g (x-y))^2 ∂densityLaw (sys.density r)) ≤ V₀*logN*(N:ℝ)^(e*β) := by
    rw [← hscale]
    exact (hg r ht x).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hV₀.le hlog) (rpow_pos_of_pos hε _).le)
  have goal := sys.rows_of_tails (δ := (N:ℝ)^(-θ)) (V := 2*(N:ℝ)^(-γ)) slope
    (fun r ht => hmean hε (hdens r ht))
    (fun r ht => (hN₀ N hN).1 sys hp hpN hbatch ht f (measurable_mollify j hm ε) (range ha hf)
      (variance hV (fun r ht => hvar hε hε₁ (hdens r ht) f hf) r ht))
    (fun r ht => by
      simpa only [neg_zero,rpow_zero] using (hN₀ N hN).2 sys hp hpN hbatch ht slope hmL (range hla hsbound)
        (variance hW (fun r ht => hvarL hε hε₁ (hdens r ht) slope hsbound) r ht))
  convert goal using 1; ring

theorem uniform_newtonian_envelope {d : ℕ} (hd : 2 ≤ d) (u₀ : Space d → ℝ)
    {K : Space d → ℝ} (j : Mollifier d) {ρ β α T : ℝ} (hT : 0 < T)
    (hβ : 0 < β) (hα : 0 < α) (win : RateWindow d ρ β α) (hk : NewtonianEnvelope K) :
    UniformTrajectory u₀ K j ρ β α T := by
  obtain ⟨θ,M,hθ,hwin,hM,lower,rows⟩ := newtonian_reference_rows (response := expResponse) (T := T) hd u₀ j hβ hα win hk
  exact uniform_from_reference_rows hT hθ hwin hM lower rows

theorem uniform_newton_high_dim {d : ℕ} (hd : 3 ≤ d) (u₀ : Space d → ℝ) (j : Mollifier d)
    {χ ρ β α T : ℝ} (hχ : 0 < χ) (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α)
    (win : RateWindow d ρ β α) : UniformTrajectory u₀ (newton χ) j ρ β α T :=
  uniform_newtonian_envelope (by omega) u₀ j hT hβ hα win (newton_envelope hd hχ)

theorem uniform_screened {d : ℕ} (hd : 2 ≤ d) (u₀ : Space d → ℝ) (j : Mollifier d)
    {χ ρ β α T : ℝ} (hχ : 0 < χ) (hT : 0 < T) (hβ : 0 < β) (hα : 0 < α)
    (win : RateWindow d ρ β α) : UniformTrajectory u₀ (screened χ) j ρ β α T :=
  uniform_newtonian_envelope hd u₀ j hT hβ hα win (screened_envelope hd hχ)

end SignalDiffusion
