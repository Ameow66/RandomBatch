module

public import SignalDiffusion.PlanarDiffusion
public import SignalDiffusion.TimeClosure

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Topology
namespace SignalDiffusion
open RBMProof (Space Mollifier)

theorem meshIntegral_sq_eq (a : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    meshIntegral (fun r => (a r)^2) t n =
      ∫ r in Ioc 0 t, (a (dyadicLeft t n r))^2 := by
  let h := t/(2:ℝ)^n
  have hh : 0 < h := div_pos ht (by positivity)
  have hlen : ((2^n:ℕ):ℝ)*h = t := by dsimp [h]; push_cast; field_simp
  have he := integral_on_mesh hh (2^n) (f := fun r => (a (dyadicLeft t n r))^2)
    (fun j => (a ((j:ℝ)*h))^2) (by
      intro j _ r hr
      rw [dyadicLeft_on_subcell ht hh n j 1 (by decide) (by simp [h]) hr]
      simp)
  rw [hlen,intervalIntegral.integral_of_le ht.le] at he
  exact he.2.symm

theorem meshIntegral_sq_le (a : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hi : MemLp a 2 (volume.restrict (Ioc 0 t))) :
    meshIntegral (fun r => (a r)^2) t n ≤ 2*((∫ r in Ioc 0 t, (a r)^2) +
      ∫ r in Ioc 0 t, (a (dyadicLeft t n r)-a r)^2) := by
  have hs := dyadic_sample_memLp a ht n
  have hd := (hs.sub hi).integrable_sq
  have hb : IntegrableOn (fun r => 2*((a r)^2+(a (dyadicLeft t n r)-a r)^2)) (Ioc 0 t) :=
    (hi.integrable_sq.add hd).const_mul 2
  rw [meshIntegral_sq_eq a ht,← integral_add (f := fun r => (a r)^2)
    (g := fun r => (a (dyadicLeft t n r)-a r)^2) hi.integrable_sq hd,← integral_const_mul]
  exact integral_mono hs.integrable_sq hb fun r => by nlinarith [sq_nonneg (2*a r-a (dyadicLeft t n r))]

/-- A time-integrable deterministic clock need not have bounded left-endpoint
Riemann sums. Here that bound follows from the reference equation's time-L²
approximation. One common radius and energy level work for all horizons;
the sufficiently fine mesh may depend on the horizon. -/
theorem Coupling.planar_clock_mesh {N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ : Space 2 → ℝ} (j : Mollifier 2)
    {ε χ τ T : ℝ} (hε : 0 < ε) (hχ : 0 < χ) (hmax : χ ≤ 4*Real.pi)
    (sys : Coupling 2 N p Ω P u₀ (mollify j (planarNewton χ) ε) τ T) (i : Fin N) :
    let K := mollify j (planarNewton χ) ε
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc 0 T, ∀ᶠ n in atTop,
      meshIntegral (fun r => (amplitude (meanSignal K (sys.density r) 0))^2) t n ≤ B := by
  intro K
  let a (r : ℝ) (ω : Ω) := amplitude (meanSignal K (sys.density r) (sys.reference r ω i))
  let g (r : ℝ) := (amplitude (meanSignal K (sys.density r) 0))^2
  let good (b : ℕ) (ω : Ω) := (∀ r ∈ Icc 0 T, ‖sys.reference r ω i‖ ≤ b) ∧
    IntegrableOn (fun r => (a r ω)^2) (Ioc 0 T) ∧ (∫ r in Ioc 0 T, (a r ω)^2) ≤ b
  have existsGood : ∀ᵐ ω ∂P, ∃ b, good b ω := by
    filter_upwards [sys.continuous_paths,(sys.reference_eq i).square_integrable] with ω hw hi
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r => sys.reference r ω i) (hw i).2
    let b := ⌈max R (∫ r in Ioc 0 T, (a r ω)^2)⌉₊
    have hb := Nat.le_ceil (max R (∫ r in Ioc 0 T, (a r ω)^2))
    exact ⟨b,fun r hr => (hR r hr).trans ((le_max_left ..).trans hb),hi,(le_max_right ..).trans hb⟩
  obtain ⟨b,hb⟩ : ∃ b : ℕ, ¬ (∀ᵐ ω ∂P, ¬ good b ω) := by
    by_contra! h
    obtain ⟨ω,⟨b,hgood⟩,hno⟩ := (existsGood.and (ae_all_iff.mpr h)).exists
    exact hno b hgood
  obtain ⟨L,hL,hamp⟩ := planar_amplitude_comparison j hχ hmax
  let A := L*(1+(b:ℝ)/ε)^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*(2*((b:ℝ)+1)),by positivity,fun t ht => ?_⟩
  by_contra! hfail
  obtain ⟨v,hv,hvfail⟩ := extraction_of_frequently_atTop hfail
  have conv := ((sys.reference_eq i).mesh_energy t ⟨ht.1.le,ht.2⟩).comp hv.tendsto_atTop
  obtain ⟨w,hw,hae⟩ := conv.exists_seq_tendsto_ae
  obtain ⟨ω,hgood,hl⟩ : ∃ ω, good b ω ∧ Tendsto
      (fun m => ∫ r in Ioc 0 t, (a (dyadicLeft t (v (w m)) r) ω-a r ω)^2) atTop (𝓝 0) := by
    by_contra! h
    apply hb
    filter_upwards [hae] with ω hl
    exact fun hg => h ω hg hl
  obtain ⟨m,hm⟩ := (hl.eventually_lt_const zero_lt_one).exists
  let k := v (w m)
  have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hi := memLp_of_integrable_square_nonneg (ae_of_all _ fun r => sqrt_nonneg _)
    (Integrable.mono_measure hgood.2.1 hμ)
  have he : (∫ r in Ioc 0 t, (a r ω)^2) ≤ b :=
    (setIntegral_mono_set (s := Ioc 0 t) (t := Ioc 0 T) hgood.2.1 (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hr => ⟨hr.1,hr.2.trans ht.2⟩)).trans hgood.2.2
  have hs := meshIntegral_sq_le (fun r => a r ω) ht.1 k hi
  have hsa : meshIntegral (fun r => (a r ω)^2) t k ≤ 2*((b:ℝ)+1) := by linarith only [hs,he,hm]
  have hdom (r : ℝ) (hr : r ∈ Icc 0 T) : g r ≤ A*(a r ω)^2 := by
    have z := hamp hε (sys.density_nonneg r hr) (sys.density_mass r hr) (sys.mean_integrable r hr) 0 (sys.reference r ω i)
    rw [zero_sub,norm_neg] at z
    exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right (hgood.1 r hr) hε.le) _) 2) hL.le) (sq_nonneg _))
  have hmesh : meshIntegral g t k ≤ A*meshIntegral (fun r => (a r ω)^2) t k := by
    unfold meshIntegral
    rw [mul_left_comm A,Finset.mul_sum (a := A)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg ht.1.le (by positivity))
    apply sum_le_sum
    intro j hj
    have hj' : (j:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hlen : (2:ℝ)^k*(t/2^k)=t := by field_simp
    exact hdom _ ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.1.le (by positivity)),
      ((mul_le_mul_of_nonneg_right hj' (div_nonneg ht.1.le (by positivity))).trans_eq hlen).trans ht.2⟩
  exact (not_lt_of_ge (hmesh.trans (mul_le_mul_of_nonneg_left hsa hA))) (hvfail (w m))

end SignalDiffusion
