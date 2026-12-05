module

public import SignalDiffusion.PlanarTailTools

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier BoundedDensity densityLaw)

universe w

/-- Uniform moments of the reference marginals, in physical position. -/
def UniformPlanarMoments (u₀ K : Space 2 → ℝ) (j : Mollifier 2) (T : ℝ) (response : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε τ : ℝ}, 0 < ε → ε ≤ 1 → ∀ {N p : ℕ} {Ω : Type w}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j K ε) τ T response) (_i : Fin N) (t : ℝ),
    t ∈ Icc 0 T → Integrable (fun y => (1+‖y‖)^m) (densityLaw (sys.density t)) ∧
      (∫ y, (1+‖y‖)^m ∂densityLaw (sys.density t)) ≤ M

theorem planar_rows_of_moments {response : ℝ → ℝ} {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ ρ β δ θ T : ℝ}
    (hχ : 0 < χ) (hβ : 0 < β) (hδ : 0 < δ)
    (h₁ : 4*δ+2*θ < ρ) (h₂ : 2*δ+θ < ρ) (h₃ : 6*δ < ρ) (h₄ : (3/2)*β < ρ)
    (moments : UniformPlanarMoments.{w} u₀ (planarNewton χ) j T response)
    {c D γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ C A B : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ N p : ℕ,
    N₀ ≤ N → 2 ≤ p → p ≤ N → c*(N:ℝ)^ρ ≤ ((p-1:ℕ):ℝ) →
    ∀ {τ : ℝ} {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ((N:ℝ)^(-β))) τ T response),
    (∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, sys.density t y ≤ D) →
    sys.planarRows ((N:ℝ)^(-β)) C (A*(N:ℝ)^(-θ)) (B*(N:ℝ)^(-γ)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (θ/δ+1)
  obtain ⟨v,hv⟩ := exists_nat_gt ((γ+1)/δ)
  have hm' : θ ≤ δ*((m:ℝ)-1) := by
    have := (div_lt_iff₀ hδ).mp (by linarith : θ/δ < (m:ℝ)-1); linarith
  have hv' : γ+1 ≤ δ*(v:ℝ) := by linarith [(div_lt_iff₀ hδ).mp hv]
  obtain ⟨M₁,hM₁,mom₁⟩ := moments (m+1)
  obtain ⟨M₂,hM₂,mom₂⟩ := moments v
  obtain ⟨M₃,hM₃,mom₃⟩ := moments 3
  obtain ⟨V,hV,cap⟩ := planar_cap_moments (le_max_left 0 D)
  obtain ⟨H,hH,osc⟩ := planar_cutoff_oscillation j hχ hβ hδ
  have fRate := observable_sampling_rate (B₀ := 2*H) (V₀ := (2*H)^2) (θ := θ)
    h₁ h₂ hγ hc (by positivity) (by positivity)
  have gRate := observable_sampling_rate (ρ := ρ) (B₀ := 1) (V₀ := 1) (θ := 0) (v := 6*δ) (b := 3*δ)
    (by linarith) (by linarith) hγ hc zero_lt_one zero_lt_one
  have lRate := observable_sampling_rate (ρ := ρ) (B₀ := 1) (V₀ := V) (θ := 0) (v := (3/2)*β) (b := (3/2)*β)
    (by linarith) (by linarith) hγ hc zero_lt_one hV
  obtain ⟨N₀,hrates⟩ := eventually_atTop.mp (fRate.and (gRate.and lRate))
  refine ⟨1+M₃+V,1+2*H*M₁,M₂+6,by positivity,by positivity,by positivity,N₀,?_⟩
  intro N p hN hp hpN hbatch τ Ω _ P _ sys hDensity t ht
  let tag : Fin N := ⟨0,by omega⟩
  let ε := (N:ℝ)^(-β)
  let R := (N:ℝ)^δ
  let K := mollify j (planarNewton χ) ε
  let Q := densityLaw (sys.density t)
  let _ : IsProbabilityMeasure Q := (sys.marginal tag t ht).isProbabilityMeasure_iff.mp inferInstance
  let Y := sys.reference t
  let sh (ω : Ω) := sys.driver.shuffle ⌊t/τ⌋₊ ω
  let f := clippedSignal K R
  let g (z : Space 2 × Space 2) := (min (positionWeight z.2) R)^3
  let l (z : Space 2 × Space 2) := cappedInverse ε (3/2) (z.1-z.2)
  let bad (F : Space 2 × Space 2 → ℝ) (s : ℝ) := {ω | ∃ i, s ≤ |rowDeviation sys.layout (sh ω) F (Y ω) Q i|}
  let out := {ω | ∃ i, R < positionWeight (Y ω i)}
  let b₁ := bad f ((N:ℝ)^(-θ))
  let b₂ := bad g 1
  let b₃ := bad l 1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hn
  have he : 0 < ε := rpow_pos_of_pos hn' _
  have he₁ : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hβ.le)
  have hR : 1 ≤ R := one_le_rpow hn hδ.le
  have hR' := zero_lt_one.trans_le hR
  have power (q : ℕ) : R^q = (N:ℝ)^((q:ℝ)*δ) := by
    rw [← rpow_natCast,show R = (N:ℝ)^δ from rfl,← rpow_mul hn'.le]; congr 1; ring
  have inv : ε^(-(3/2:ℝ))=(N:ℝ)^((3/2)*β) := by rw [show ε = (N:ℝ)^(-β) from rfl,← rpow_mul hn'.le]; congr 1; ring
  let logN := log (exp 1*(N:ℝ))
  have hlog : 1 ≤ logN := by dsimp [logN]; rw [log_mul (exp_pos _).ne' hn'.ne',log_exp]; linarith [log_nonneg hn]
  have inflate {a b : ℝ} (ha : 0 ≤ a) : a*(N:ℝ)^b ≤ a*logN*(N:ℝ)^b :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hlog) (rpow_pos_of_pos hn' _).le
  have hmK : Measurable K := measurable_mollify j (by unfold planarNewton; fun_prop) ε
  have hosc := osc (show 1≤N by omega)
  have hfw z := clipped_signal_bound hH.le hR'.le hosc z
  have uniformSquare {F : Space 2 × Space 2 → ℝ} {a : ℝ} (ha : 0 ≤ a) (hb : ∀ z, |F z| ≤ a) (x : Space 2) :
      (∫ y, (F (x,y))^2 ∂Q) ≤ a^2 := by
    apply (integral_mono_of_nonneg (ae_of_all Q fun _ => sq_nonneg _) (integrable_const (a^2)) (ae_of_all Q fun y => ?_)).trans_eq (by simp)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (x,y)) 2
  have fTail : P.real b₁ ≤ 2*(N:ℝ)^(-γ) := by
    apply (hrates N hN).1 sys hp hpN hbatch ht f (measurable_clippedSignal hmK R)
    · intro z; apply (hfw z).trans; rw [power 2]; exact inflate (by positivity)
    · intro x
      apply (uniformSquare (F := f) (by positivity : 0 ≤ (2*H)*R^2) hfw x).trans
      rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,power 4]; exact inflate (by positivity)
  have hg (z : Space 2 × Space 2) : |g z| ≤ R^3 := by
    have hm : 0 ≤ min (positionWeight z.2) R := le_min (zero_le_one.trans (positionWeight_one _)) hR'.le
    rw [show g z = (min (positionWeight z.2) R)^3 from rfl,abs_of_nonneg (pow_nonneg hm 3)]
    exact pow_le_pow_left₀ hm (min_le_right ..) _
  have gTail : P.real b₂ ≤ 2*(N:ℝ)^(-γ) := by
    have z := (hrates N hN).2.1 sys hp hpN hbatch ht g (by dsimp [g,positionWeight]; fun_prop)
    simp only [neg_zero,rpow_zero] at z
    apply z
    · intro a; apply (hg a).trans; simpa only [power,one_mul,Nat.cast_ofNat] using inflate (a := 1) (b := 3*δ) zero_le_one
    · intro x; apply (uniformSquare (F := g) (pow_nonneg hR'.le 3) hg x).trans
      rw [← pow_mul,show (3:ℕ)*2=6 by decide,power 6]; simpa only [one_mul,Nat.cast_ofNat] using inflate (a := 1) (b := 6*δ) zero_le_one
  have hdens : BoundedDensity (sys.density t) (max 0 D) := ⟨sys.density_measurable.comp (measurable_const.prodMk measurable_id),
    sys.density_nonneg t ht,sys.density_mass t ht,(hDensity t ht).mono fun _ hy => hy.trans (le_max_right ..)⟩
  have lTail : P.real b₃ ≤ 2*(N:ℝ)^(-γ) := by
    have z := (hrates N hN).2.2 sys hp hpN hbatch ht l (by dsimp [l,cappedInverse]; fun_prop)
    simp only [neg_zero,rpow_zero] at z
    apply z
    · intro z; obtain ⟨hpos,hb⟩ := cappedInverse_bound he (by norm_num : (0:ℝ)≤3/2) (z.1-z.2)
      change |cappedInverse _ _ _| ≤ _; rw [abs_of_nonneg hpos,one_mul]; rw [inv] at hb
      exact hb.trans (le_mul_of_one_le_left (rpow_pos_of_pos hn' _).le hlog)
    · intro x; apply (cap hdens he x).2.trans; rw [inv]; exact inflate hV.le
  obtain ⟨hmi,hmb⟩ := mom₂ he he₁ sys tag t ht
  have boundOut : P.real out ≤ M₂*(N:ℝ)^(-γ) := by
    apply (sys.position_tail ht hR' v hmi hmb).trans
    rw [power,div_eq_mul_inv,← rpow_neg hn'.le]
    calc (N:ℝ)*(M₂*(N:ℝ)^(-((v:ℝ)*δ))) = M₂*(N:ℝ)^(1-((v:ℝ)*δ)) := by rw [sub_eq_add_neg,rpow_add hn',rpow_one]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by linarith)) hM₂
  refine ⟨out ∪ b₁ ∪ b₂ ∪ b₃,?_,?_⟩
  · have u₁ := measureReal_union_le (μ := P) out b₁
    have u₂ := measureReal_union_le (μ := P) (out ∪ b₁) b₂
    have u₃ := measureReal_union_le (μ := P) (out ∪ b₁ ∪ b₂) b₃
    linarith only [u₁,u₂,u₃,boundOut,fTail,gTail,lTail]
  · intro ω hω
    dsimp only
    intro i
    have outside := not_or.mp hω
    have outside₂ := not_or.mp outside.1
    have outside₁ := not_or.mp outside₂.1
    have inside (v : Fin N) : positionWeight (Y ω v) ≤ R := le_of_not_gt (fun hz => outside₁.1 ⟨v,hz⟩)
    have pass {F : Space 2 × Space 2 → ℝ} {s : ℝ} (h : ω ∉ bad F s) :
        |rowDeviation sys.layout (sh ω) F (Y ω) Q i| ≤ s := (lt_of_not_ge (fun hh => h ⟨i,hh⟩)).le
    have rowUpper (F : Space 2 × Space 2 → ℝ) {s M : ℝ} (h : ω ∉ bad F s)
        (mean : (∫ y, F (Y ω i,y) ∂Q) ≤ M) :
        batchMean sys.layout (sh ω) i (fun v => F (Y ω i,Y ω v)) ≤ M+s := by
      have hh := (abs_le.mp (pass h)).2; dsimp only [rowDeviation] at hh; linarith
    have gMean : (∫ y, g (Y ω i,y) ∂Q) ≤ M₃ := by
      obtain ⟨hi,hb⟩ := mom₃ he he₁ sys tag t ht
      apply (integral_mono_of_nonneg (ae_of_all Q fun y => pow_nonneg (le_min (zero_le_one.trans (positionWeight_one y)) hR'.le) 3) hi ?_).trans hb
      exact ae_of_all _ fun y => pow_le_pow_left₀ (le_min (zero_le_one.trans (positionWeight_one y)) hR'.le) (min_le_left ..) 3
    have r₁ := rowUpper g outside₂.2 gMean
    simp only [g,min_eq_left (inside _)] at r₁
    have r₂ := rowUpper l outside.2 (cap hdens he (Y ω i)).1
    refine ⟨r₁.trans (by linarith),r₂.trans (by linarith),?_⟩
    obtain ⟨him,hbm⟩ := mom₁ he he₁ sys tag t ht
    apply (clipped_signal_transfer sys.layout hp (sh ω) K (sys.density t) (Y ω) hR hH.le hmK hdens.measurable
      hdens.nonneg inferInstance m him hbm hosc (sys.mean_integrable t ht) inside i).trans
    have exponent : R/R^m ≤ (N:ℝ)^(-θ) := by
      rw [power,show R=(N:ℝ)^δ from rfl,← rpow_sub hn']; exact rpow_le_rpow_of_exponent_le hn (by linarith)
    have bias := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exponent (by positivity : 0 ≤ 2*H)) hM₁
    have hl := pass outside₁.2
    change |rowDeviation sys.layout (sh ω) f (Y ω) Q i| + (2*H*R/R^m)*M₁ ≤ _
    rw [mul_div_assoc (2*H) R (R^m)]
    linarith only [hl,bias]

theorem planar_reference_rows {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ ρ β δ θ T : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hT : 0 < T) (hβ : 0 < β) (hδ : 0 < δ)
    (h₁ : 4*δ+2*θ < ρ) (h₂ : 2*δ+θ < ρ) (h₃ : 6*δ < ρ) (h₄ : (3/2)*β < ρ)
    (hu : Measurable u₀) (hpos : ∀ y, 0 ≤ u₀ y) (mass : (∫ y,u₀ y)=1) (mom : AllInitialMoments u₀)
    {c D γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ C A B : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ N p : ℕ,
    N₀ ≤ N → 2 ≤ p → p ≤ N → c*(N:ℝ)^ρ ≤ ((p-1:ℕ):ℝ) →
    ∀ {τ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ((N:ℝ)^(-β))) τ T),
    (∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume, sys.density t y ≤ D) →
    sys.planarRows ((N:ℝ)^(-β)) C (A*(N:ℝ)^(-θ)) (B*(N:ℝ)^(-γ)) :=
  planar_rows_of_moments j hχ hβ hδ h₁ h₂ h₃ h₄
    (planar_reference_moments j hχ hmax hT hu hpos mass mom) hc hγ

end SignalDiffusion
