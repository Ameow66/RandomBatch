module

public import SignalDiffusion.BoundedBelowTheorem
public import SignalDiffusion.PlanarSource

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace SignalDiffusion
open RBMProof (Space Mollifier densityLaw)
universe w

/-- The uniform trajectory estimate for the planar unscreened logarithm,
including the endpoint of the allowed coupling strengths. -/
theorem uniform_planar_newton {u₀ : Space 2 → ℝ} (j : Mollifier 2) {χ ρ β α T : ℝ}
    (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi) (hT : 0 < T) (hρ : 0 < ρ)
    (hβ : 0 < β) (hα : 0 < α) (win : RateWindow 2 ρ β α)
    (hu : Measurable u₀) (hpos : ∀ x, 0 ≤ u₀ x) (mass : (∫ x,u₀ x)=1) (mom : AllInitialMoments u₀) :
    UniformTrajectory.{w} u₀ (planarNewton χ) j ρ β α T := by
  intro c D γ hc hγ
  let b := max α β
  obtain ⟨hα',hβ'⟩ := (rateWindow_two hρ).mp win
  obtain ⟨θ,hb,hθ⟩ := exists_between (show b < ρ/2 from max_lt hα' hβ')
  have θpos : 0 < θ := hα.trans ((le_max_left α β).trans_lt hb)
  obtain ⟨δ,hδ,hd⟩ := exists_between (show (0:ℝ) < min ((ρ-2*θ)/8) (ρ/12) from lt_min (by linarith) (by linarith))
  have hd₁ := hd.trans_le (min_le_left ..)
  have hd₂ := hd.trans_le (min_le_right ..)
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+γ)/(θ-b))
  let q := 2*m+2
  have ho : 1+γ < (q:ℝ)*(θ-b) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hb)).mp hm
    dsimp [q]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (sub_pos.mpr hb).le]
  have hq : (0:ℝ) < q := by dsimp [q]; positivity
  obtain ⟨C,A,B,hC,hA,hB,N₀,rows⟩ := planar_reference_rows.{w} (D := D) (u₀ := u₀) j hχ hmax hT hβ hδ
    (by linarith : 4*δ+2*θ<ρ) (by linarith) (by linarith) (by linarith) hu hpos mass mom hc
    (show 0<2*(q:ℝ)*θ+1 by positivity)
  obtain ⟨V,hV,mean⟩ := planar_reference_amplitude.{w} j hχ hmax hT (statePower_of_moments hu hpos mass mom 2)
  obtain ⟨M,hM,moment⟩ := planar_reference_moments.{w} j hχ hmax hT hu hpos mass mom (4*q)
  obtain ⟨L,hL,slope⟩ := planar_mollified_slope j hχ
  obtain ⟨H,hH,est⟩ := planar_stopped_bound.{w} m j hT hχ hmax hC hA hB hV hM hL.le
  refine ⟨H,hH,N₀,?_⟩
  intro N p hN hp hpN _ hg τ _ Ω _ P _ sys hu'
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hposN : (0:ℝ) < N := zero_lt_one.trans_le hn
  let ε := (N:ℝ)^(-β)
  let z := (N:ℝ)^(-θ)
  have hε : 0 < ε := rpow_pos_of_pos hposN _
  have hε₁ : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hβ.le)
  have hz : 0 < z := rpow_pos_of_pos hposN _
  have ha := rpow_le_rpow_of_exponent_le hn (neg_le_neg (le_max_right α β))
  have hzq : z^q = (N:ℝ)^(-((q:ℝ)*θ)) := by
    rw [← rpow_natCast,show z = (N:ℝ)^(-θ) from rfl,← rpow_mul hposN.le]; congr 1; ring
  have hfail : (z^q)^2/(N:ℝ) = (N:ℝ)^(-(2*(q:ℝ)*θ+1)) := by
    rw [hzq,← rpow_natCast,← rpow_mul hposN.le]
    conv_lhs => arg 2; rw [← rpow_one (N:ℝ)]
    rw [← rpow_sub hposN]; push_cast; congr 1; ring
  have hend := est sys (by omega) hp (rpow_nonneg hposN.le (-b)) ha hε hε₁ hz
    (fun r hr i => mean hε hε₁ sys i r hr) (slope hε) (fun r hr i => by
      obtain ⟨hi,hb'⟩ := moment hε hε₁ sys i r hr
      have law := sys.marginal i r hr
      exact ⟨law.integrable_comp hi,(law.integral_comp hi.aestronglyMeasurable).le.trans hb'⟩) (by
        change sys.planarRows ε C (A*z) (B*((z^q)^2/(N:ℝ)))
        rw [hfail]; exact rows N p hN hp hpN hg sys hu')
  apply finite_trajectory_of_moment sys hH (by omega) (le_max_left α β) q ho hend.1
  apply hend.2.trans_eq
  change H*((N:ℝ)*z^q) = _
  rw [hzq,sub_eq_add_neg,rpow_add hposN,rpow_one]

/-- Theorem 2.1, with both alternatives in the original kernel hypothesis. -/
theorem paper_theorem : PaperTheorem.{w} := by
  intro d hd u₀ K j ρ β α T hT hρ _ hβ hα win hu hpos mass hk
  rcases hk with h | ⟨rfl,χ,hχ,hmax,rfl,mom⟩
  · exact uniform_newtonian_envelope hd u₀ j hT hβ hα win h
  · have eq : newton (d := 2) χ = planarNewton χ := by funext x; simp [newton,planarNewton]
    rw [eq]
    exact uniform_planar_newton j hχ hmax hT hρ hβ hα win hu hpos mass mom

end SignalDiffusion
