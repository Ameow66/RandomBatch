module

public import SignalDiffusion.Model
public import RBMProof.RestartLaw
public import RBMProof.Bernstein

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Batches Space)

local instance (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

private def otherLabel {N p : ℕ} (b : Batches N p) (π : Equiv.Perm (Fin N))
    (i : Fin N) (j : ↥(b.partners π i)) : ↥(Finset.univ.erase i) :=
  ⟨j.val, Finset.mem_erase.mpr ⟨fun h => b.self_not_partner π i (by
    have hh := j.property
    rwa [h] at hh), Finset.mem_univ _⟩⟩

/-- At deterministic time t the actual random partition and tagged position
can be conditioned on, leaving a product law for the other positions. -/
theorem tagged_positions {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u₀ K : Space d → ℝ} {τ T : ℝ} (S : Coupling d N p Ω P u₀ K τ T response)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin N) :
    let π := S.driver.shuffle ⌊t/τ⌋₊
    let Y := fun (j : Fin N) ω => S.reference t ω j
    HasLaw (fun ω => ((π ω,Y i ω),fun j : ↥(Finset.univ.erase i) => Y j ω))
      ((P.map (fun ω => (π ω,Y i ω))).prod (Measure.pi fun _ => RBMProof.densityLaw (S.density t))) P := by
  dsimp only
  have hi := S.reference_independent.comp (fun _ f => f t) (fun _ => measurable_pi_apply t)
  have he := S.reference_shuffle.symm.comp (measurable_pi_apply ⌊t/τ⌋₊)
    (Measurable.of_eval (fun j => (measurable_pi_apply t).comp (measurable_pi_apply j)))
  have h := RBMProof.tagged_driver_product (S.law.uniform_refresh _).aemeasurable
    (fun j => (S.marginal j t ht).aemeasurable) he hi i
  have hmap (j : Fin N) := (S.marginal j t ht).map_eq
  simpa only [Function.comp_def,hmap] using h

private theorem product_tail {U V Ω : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure U} {ν : Measure V}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → U × V}
    (law : HasLaw X (μ.prod ν) P) {S : Set (U × V)} (hm : MeasurableSet S)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ a, ν.real (Prod.mk a ⁻¹' S) ≤ c) :
    P.real (X ⁻¹' S) ≤ c := by
  have he : P.real (X ⁻¹' S) = (μ.prod ν).real S := law.measureReal_eq (p := fun z => z ∈ S) hm
  rw [he, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal hc
  rw [Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal c ∂μ := lintegral_mono fun a => by
      rw [← ofReal_measureReal (measure_ne_top ν (Prod.mk a ⁻¹' S))]
      exact ENNReal.ofReal_le_ofReal (hb a)
    _ = _ := by simp

set_option maxHeartbeats 600000 in
/-- One actual RBM row of a centered scalar observable, with the tagged
position retained in g. The variance term uses exactly p-1 partners. -/
theorem random_row_bernstein {d N p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (S : Coupling d N p Ω P u₀ K τ T response) (hp : 2 ≤ p) {t : ℝ} (ht : t ∈ Icc 0 T)
    (i : Fin N) (g : Space d × Space d → ℝ) (hg : Measurable g)
    {B v x : ℝ} (hB : 0 < B) (hv : 0 < v) (hx : 0 < x)
    (hb : ∀ a z, |g (a,z)| ≤ B)
    (hc : ∀ a, ∫ z, g (a,z) ∂RBMProof.densityLaw (S.density t) = 0)
    (hvar : ∀ a, ∫ z, g (a,z)^2 ∂RBMProof.densityLaw (S.density t) ≤ v) :
    P.real {ω | 2 * Real.sqrt ((((p-1 : ℕ) : ℝ)*v)*x) + B*x ≤
      |∑ j ∈ S.layout.partners (S.driver.shuffle ⌊t/τ⌋₊ ω) i,
        g (S.reference t ω i,S.reference t ω j)|} ≤ 2*Real.exp (-x) := by
  classical
  let I := ↥(Finset.univ.erase i)
  let E := Space d
  let A := Equiv.Perm (Fin N) × E
  let Q := RBMProof.densityLaw (S.density t)
  let _ : IsProbabilityMeasure Q := (S.marginal i t ht).isProbabilityMeasure_iff.mp inferInstance
  let μ := P.map (fun ω => (S.driver.shuffle ⌊t/τ⌋₊ ω, S.reference t ω i))
  have hmμ := (S.law.uniform_refresh ⌊t/τ⌋₊).aemeasurable.prodMk (S.marginal i t ht).aemeasurable
  let _ : IsProbabilityMeasure μ := (hasLaw_map hmμ).isProbabilityMeasure_iff.mp inferInstance
  let ν := Measure.pi (fun _ : I => Q)
  let row (π : Equiv.Perm (Fin N)) (a : E) (z : I → E) :=
    ∑ j : ↥(S.layout.partners π i), g (a,z (otherLabel S.layout π i j))
  let level := 2 * Real.sqrt ((((p-1 : ℕ) : ℝ)*v)*x) + B*x
  let stat (z : (Equiv.Perm (Fin N)) × (E × (I → E))) := row z.1 z.2.1 z.2.2
  let assoc (z : A × (I → E)) := (z.1.1, (z.1.2, z.2))
  let event : Set (A × (I → E)) := {z | level ≤ |stat (assoc z)|}
  have hmrow : Measurable stat := by
    apply measurable_from_prod_countable_right
    intro π
    exact Finset.measurable_fun_sum (f := fun (j : ↥(S.layout.partners π i)) (y : E × (I → E)) =>
      g (y.1,y.2 (otherLabel S.layout π i j))) Finset.univ fun j _ =>
        hg.comp (measurable_fst.prodMk ((measurable_pi_apply (otherLabel S.layout π i j)).comp measurable_snd))
  have hsplit : Measurable assoc :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hstat := Measurable.comp (g := stat) (f := assoc) hmrow hsplit
  have habs := Measurable.comp (g := abs) (f := stat ∘ assoc)
    (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable hstat
  have hme := measurableSet_le (measurable_const (a := level)) habs
  have hslice (a : A) : ν.real (Prod.mk a ⁻¹' event) ≤ 2*Real.exp (-x) := by
    let J := ↥(S.layout.partners a.1 i)
    let f := otherLabel S.layout a.1 i
    have hfi : Function.Injective f := fun j k h => Subtype.ext (congrArg (fun z : I => z.val) h)
    have hall : iIndepFun (fun (j : I) (z : I → E) => z j) ν :=
      iIndepFun_pi (fun j => (measurable_id (α := E)).aemeasurable)
    have hi := iIndepFun.precomp hfi hall
    have hobs : Measurable (fun z : E => g (a.2,z)) := hg.comp (measurable_const.prodMk measurable_id)
    have hl (j : J) : HasLaw (fun z : I → E => z (f j)) Q ν :=
      (measurePreserving_eval (fun _ : I => Q) (f j)).hasLaw
    have hm (j : J) := hobs.comp_aemeasurable (hl j).aemeasurable
    have hn : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
    have htail := RBMProof.bernstein_independent
      (hi.comp (fun _ z => g (a.2,z)) (fun _ => hobs)) hm
      (fun j => ((hl j).integral_comp hobs.aestronglyMeasurable).trans (hc _))
      hB (fun _ => ae_of_all _ (fun _ => hb _ _)) (fun _ => v)
      (fun j => ((hl j).integral_comp (hobs.pow_const 2).aestronglyMeasurable).le.trans (hvar _))
      (V := ((p-1 : ℕ) : ℝ)*v) (mul_pos hn hv) (by simp) hx
    exact htail
  let Z (ω : Ω) : A × (I → E) := ((S.driver.shuffle ⌊t/τ⌋₊ ω,S.reference t ω i),
    fun j => S.reference t ω j)
  have hl : HasLaw Z (μ.prod ν) P := tagged_positions S ht i
  have hrow (ω : Ω) : row (S.driver.shuffle ⌊t/τ⌋₊ ω) (S.reference t ω i)
      (fun j => S.reference t ω j) =
        ∑ j ∈ S.layout.partners (S.driver.shuffle ⌊t/τ⌋₊ ω) i, g (S.reference t ω i,S.reference t ω j) :=
    Finset.sum_coe_sort (S.layout.partners (S.driver.shuffle ⌊t/τ⌋₊ ω) i)
      (fun j => g (S.reference t ω i,S.reference t ω j))
  apply le_trans _ (product_tail hl hme (by positivity) hslice)
  apply measureReal_mono _ (measure_ne_top P _)
  intro ω hω
  change level ≤ |row (S.driver.shuffle ⌊t/τ⌋₊ ω) (S.reference t ω i) (fun j => S.reference t ω j)|
  rw [hrow]
  exact hω

end SignalDiffusion
