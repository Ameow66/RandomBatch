module

public import SignalDiffusion.Statement

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace SignalDiffusion
open RBMProof (Space Batches Mollifier)

theorem mollify_constant {d : ℕ} (j : Mollifier d) (c ε : ℝ) :
    mollify j (fun _ => c) ε = fun _ => c := by
  funext x
  simp [mollify, integral_mul_const, j.mass]

theorem batchSignal_constant {N p d : ℕ} (layout : Batches N p) (hp : 2 ≤ p)
    (π : Equiv.Perm (Fin N)) (x : Fin N → Space d) (i : Fin N) (c : ℝ) :
    batchSignal layout π (fun _ => c) x i = c := by
  have hn : ((p-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  simp [batchSignal, batchMean, hn]

theorem itoSum_congr_on {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℝ → Ω → E) {a b : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hab : ∀ r ∈ Icc 0 t, a r = b r) (k : ℕ) : itoSum W a t k = itoSum W b t k := by
  funext ω
  apply Finset.sum_congr rfl
  intro l hl
  have h : (l:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (Finset.mem_range.mp hl).le
  have hpos : 0 < (2:ℝ)^k := by positivity
  rw [hab _ ⟨by positivity, (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left h ht)⟩]

theorem constant_paths_equal {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ : Space d → ℝ} {c τ T : ℝ} (hT : 0 ≤ T) (hp : 2 ≤ p)
    {F : Space d → ℝ} (hF : F = fun _ => c) (S : Coupling d N p Ω P u₀ F τ T) :
    ∀ᵐ ω ∂P, ∀ i t, t ∈ Icc 0 T → S.particle t ω i = S.reference t ω i := by
  subst F
  have he (i : Fin N) (t : Icc (0:ℝ) T) :
      ∀ᵐ ω ∂P, S.particle t ω i = S.reference t ω i := by
    have hu := (S.particle_eq i).sums t t.property
    have hv := (S.reference_eq i).sums t t.property
    have hsum k := itoSum_congr_on (S.driver.brownian i) (a := fun r ω =>
      responseAmplitude expResponse (batchSignal S.layout (S.driver.shuffle ⌊r/τ⌋₊ ω) (fun _ => c)
        (S.particle r ω) i)) (b := fun r ω =>
      responseAmplitude expResponse (meanSignal (fun _ => c) (S.density r) (S.reference r ω i)))
      t.property.1 (fun r hr => by
        funext ω
        rw [batchSignal_constant _ hp]
        simp [meanSignal, integral_const_mul, S.density_mass r ⟨hr.1,hr.2.trans t.property.2⟩]) k
    rw [funext hsum] at hu
    filter_upwards [tendstoInMeasure_ae_unique hu hv] with ω hw
    exact sub_left_inj.mp hw
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) T)
  filter_upwards [S.continuous_paths, ae_all_iff.2 (fun i => ae_all_iff.2 (fun n => he i (z n)))]
    with ω hc hw
  intro i t ht
  have eq := hz.equalizer (hc i).1.domRestrict (hc i).2.domRestrict (funext (hw i))
  exact congrFun eq ⟨t,ht⟩

theorem constant_uniform {d : ℕ} {u₀ : Space d → ℝ} (c : ℝ) {j : Mollifier d}
    {ρ β α T : ℝ} (hT : 0 ≤ T) : UniformTrajectory u₀ (fun _ => c) j ρ β α T := by
  intro _ _ γ _ _
  refine ⟨1,zero_lt_one,0,?_⟩
  intro N p _ hp hpN _ _ τ _ Ω _ P _ sys _
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc := mollify_constant j c ((N : ℝ)^(-β))
  have ha : ∀ᵐ ω ∂P, ∀ i t, t ∈ Icc 0 T → sys.particle t ω i = sys.reference t ω i := by
    exact constant_paths_equal hT hp hc sys
  have hz : P (hit sys.particle sys.reference T ((N : ℝ)^(-α))) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with ω hω
    rintro ⟨t, ht, i, hi⟩
    rw [hω i t ht, sub_self, norm_zero] at hi
    exact (not_le_of_gt (Real.rpow_pos_of_pos hN (-α))) hi
  change P.real (hit sys.particle sys.reference T _) ≤ _
  rw [measureReal_def, hz]
  positivity

theorem constant_trajectory {d : ℕ} {u₀ : Space d → ℝ} (c : ℝ) {j : Mollifier d}
    {ρ β T : ℝ} (hT : 0 ≤ T) (S : SystemSequence d u₀ (fun _ => c) j ρ β T)
    (α : ℝ) : TrajectoryEstimate S α :=
  (constant_uniform c hT).along_sequence S

end SignalDiffusion
