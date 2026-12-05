module

public import SignalDiffusion.ReferenceRows
public import SignalDiffusion.SamplingRate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SignalDiffusion
open RBMProof (Space Mollifier)
universe w

/-- Quantitative fixed-time inputs for a raw potential. A single slope
observable controls both the increments of the mollified kernel and the
empirical row in the independent reference configuration. -/
def ReferenceRowCriterion {d : ℕ} (u₀ K : Space d → ℝ) (j : Mollifier d) (ρ β θ T : ℝ)
    (response : ℝ → ℝ := expResponse) : Prop :=
  ∀ c D γ : ℝ, 0 < c → 0 < γ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ N p : ℕ, N₀ ≤ N → 2 ≤ p → p ≤ N → p ∣ N →
    c*(N:ℝ)^ρ ≤ ((p-1 : ℕ) : ℝ) → ∀ τ : ℝ, 0 < τ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (sys : Coupling d N p Ω P u₀ (mollify j K ((N:ℝ)^(-β))) τ T response),
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, sys.density t x ≤ D) →
    ∃ slope : Space d → ℝ, (∀ z, 0 ≤ slope z) ∧ (∀ z, slope (-z) = slope z) ∧
      (∀ z h, ‖h‖ ≤ 2*(N:ℝ)^(-β) → |mollify j K ((N:ℝ)^(-β)) (z+h)-mollify j K ((N:ℝ)^(-β)) z| ≤
        slope z * ‖h‖) ∧ sys.referenceRows slope C ((N:ℝ)^(-θ)) (A*(N:ℝ)^(-γ))

theorem uniform_from_controlled_rows {d : ℕ} {u₀ K : Space d → ℝ} {j : Mollifier d}
    {ρ β α θ T : ℝ} (hT : 0 < T) (hθ : 0 < θ) (window : max α β < θ) {response : ℝ → ℝ} {bound gain : ℝ}
    (hbound : 0 ≤ bound) (hgain : 0 ≤ gain)
    (control : ∀ {N p : ℕ} {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {τ ε : ℝ} (sys : Coupling d N p Ω P u₀ (mollify j K ε) τ T response), 2 ≤ p → sys.amplitudeControl bound gain)
    (rows : ReferenceRowCriterion.{w} u₀ K j ρ β θ T response) :
    UniformTrajectory.{w} u₀ K j ρ β α T response := by
  intro c D γ hc hγ
  let b := max α β
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+γ)/(θ-b))
  let q := 2*m+2
  have ho : 1+γ < (q:ℝ)*(θ-b) := by
    have h := (div_lt_iff₀ (sub_pos.mpr window)).mp hm
    dsimp [q]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (sub_pos.mpr window).le]
  have hq : (0:ℝ) < q := by dsimp [q]; positivity
  obtain ⟨C,A,hC,hA,N₀,hrows⟩ := rows c D ((q:ℝ)*θ) hc (mul_pos hq hθ)
  obtain ⟨H,hH,hend⟩ := stopped_bound_from_controlled_rows (response := response) d m hT hbound hgain hC hA
  refine ⟨H,hH,N₀,?_⟩
  intro N p hN hp hpN hd hg τ hτ Ω _ P _ sys hu
  obtain ⟨slope,nn,sym,hs,hrow⟩ := hrows N p hN hp hpN hd hg τ hτ Ω P sys hu
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : (0:ℝ) < N := zero_lt_one.trans_le hn
  have hpow : ((N:ℝ)^(-θ))^q = (N:ℝ)^(-((q:ℝ)*θ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hpos.le]; congr 1; ring
  have hε := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (le_max_right α β))
  have h' := hend sys (Real.rpow_nonneg hpos.le (-b)) hε (Real.rpow_nonneg hpos.le (-θ))
    (control sys hp) slope nn sym hs (by
      change sys.referenceRows slope C ((N:ℝ)^(-θ)) (A*((N:ℝ)^(-θ))^q)
      rwa [hpow])
  apply finite_trajectory_of_moment sys hH (by omega) (le_max_left α β) q ho h'.1
  apply h'.2.trans_eq
  rw [hpow,show (1:ℝ)-(q:ℝ)*θ=1+(-((q:ℝ)*θ)) by ring,Real.rpow_add hpos,Real.rpow_one]

theorem uniform_from_reference_rows {d : ℕ} {u₀ K : Space d → ℝ} {j : Mollifier d}
    {ρ β α θ T : ℝ} (hT : 0 < T) (hθ : 0 < θ) (window : max α β < θ) {M : ℝ}
    (hM : 0 ≤ M) (lower : ∀ z, -M ≤ K z) (rows : ReferenceRowCriterion.{w} u₀ K j ρ β θ T) :
    UniformTrajectory.{w} u₀ K j ρ β α T :=
  uniform_from_controlled_rows hT hθ window (Real.sqrt_nonneg _) (Real.exp_pos _).le
    (fun sys hp => sys.exponential_amplitude_control hp (mollify_lower j hM lower _)) rows

end SignalDiffusion
