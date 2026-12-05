module

public import SignalDiffusion.StateMoment

@[expose] public section
noncomputable section
open Real MeasureTheory Set Finset Filter
namespace SignalDiffusion

variable {response : ℝ → ℝ}
open RBMProof (Space)

def meshNear {d : ℕ} (x z : Space d) : Prop := ∀ c : Fin d, |x c-z c| ≤ 1

def meshStateFactor (d q : ℕ) : ℝ := 1+(d:ℝ)*(2:ℝ)^q

theorem statePower_near {d q : ℕ} {x z : Space d} (h : meshNear x z) :
    statePower q x ≤ meshStateFactor d q*statePower q z := by
  have hz := statePower_one_le q z
  have one (c : Fin d) : |x c|^q ≤ (2:ℝ)^q*statePower q z := by
    have hb : |x c| ≤ |z c|+1 := by linarith [abs_le.mp (h c),abs_sub_abs_le_abs_sub (x c) (z c),h c]
    have hb' : |z c|+1 ≤ 2*max 1 |z c| := by linarith [le_max_left (1:ℝ) |z c|,le_max_right (1:ℝ) |z c|]
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hb.trans hb') q
    rw [mul_pow] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total 1 |z c| with h | h
    · rw [max_eq_right h]; exact statePower_coord _ _ _
    · simpa only [max_eq_left h,one_pow] using hz
  have hs := sum_le_sum (s := (univ : Finset (Fin d))) fun c _ => one c
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  dsimp only [meshStateFactor,statePower] at *; linarith only [hs,hz]

open Classical in
/-- The auxiliary sum follows the actual coefficient whenever every
coordinate of the numerical state is within one of the observed state. -/
def tameState {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Space d) (a : ℕ → Ω → ℝ)
    (G : ℕ → Ω → Space d) : ℕ → Ω → Space d
  | 0 => X 0
  | n+1 => fun ω => tameState X a G n ω+
      (if meshNear (X n ω) (tameState X a G n ω) then a n ω else 0) • G n ω

def rawState {d : ℕ} {Ω : Type*} (X₀ : Ω → Space d) (a : ℕ → Ω → ℝ)
    (G : ℕ → Ω → Space d) (n : ℕ) (ω : Ω) : Space d := X₀ ω+∑ j ∈ range n, a j ω • G j ω

theorem tameState_eq_raw {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Space d) (a : ℕ → Ω → ℝ)
    (G : ℕ → Ω → Space d) (n : ℕ) (ω : Ω)
    (h : ∀ j < n, meshNear (X j ω) (rawState (X 0) a G j ω)) :
    tameState X a G n ω = rawState (X 0) a G n ω := by
  induction n with
  | zero => simp [tameState,rawState]
  | succ n ih =>
    have eq := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))
    have near : meshNear (X n ω) (tameState X a G n ω) := eq.symm ▸ h n (Nat.lt_succ_self _)
    simp only [tameState,ite_eq_left near,eq]
    simp only [rawState,sum_range_succ,add_assoc]

theorem Coupling.tame_mesh_moment {d N p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ K : Space d → ℝ} {τ T : ℝ}
    (sys : Coupling d N p Ω P u₀ K τ T response) (i : Fin N) (k : ℕ) (even : Even (k+2))
    (l : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (X : ℕ → Ω → Space d)
    (a : ℕ → Ω → ℝ) (g : ℕ → ℝ) (hg : ∀ j < l, 0 ≤ g j)
    (hx : ∀ j ≤ l, Measurable[sys.filtration ((j:ℝ)*h)] (X j))
    (ha : ∀ j < l, Measurable[sys.filtration ((j:ℝ)*h)] (a j))
    (growth : ∀ j < l, ∀ ω, |a j ω|^(k+2) ≤ g j*statePower (k+2) (X j ω))
    (initial : Integrable (fun ω => statePower (k+2) (X 0 ω)) P) :
    let G (j : ℕ) (ω : Ω) := sys.driver.brownian i (((j+1:ℕ):ℝ)*h) ω - sys.driver.brownian i ((j:ℝ)*h) ω
    let Z := tameState X a G
    let C := meshStateFactor d (k+2)
    Integrable (fun ω => statePower (k+2) (Z l ω)) P ∧
    (∫ ω, statePower (k+2) (Z l ω) ∂P) ≤ (∫ ω, statePower (k+2) (X 0 ω) ∂P)*
      exp (gaussianMomentConstant k*((l:ℝ)*h+(d:ℝ)*C*(h*∑ j ∈ range l, g j))) := by
  classical
  intro G Z C
  let t (j : ℕ) := (j:ℝ)*h
  have hmono : Monotone t := fun j u hju => mul_le_mul_of_nonneg_right (by exact_mod_cast hju) hh
  let b (j : ℕ) (ω : Ω) := if meshNear (X j ω) (Z j ω) then a j ω else 0
  have hme (j : ℕ) (hj : j < l) (hz : Measurable[sys.filtration (t j)] (Z j)) :
      Measurable[sys.filtration (t j)] (b j) := by
    apply (ha j hj).ite _ measurable_const
    change MeasurableSet[sys.filtration (t j)] {ω | ∀ c : Fin d, |X j ω c-Z j ω c| ≤ 1}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro c
    have hproj := (EuclideanSpace.proj c : Space d →L[ℝ] ℝ).continuous.measurable
    exact measurableSet_le (continuous_abs.measurable.comp ((hproj.comp (hx j hj.le)).sub (hproj.comp hz))) measurable_const
  have hmZ : ∀ j ≤ l, Measurable[sys.filtration (t j)] (Z j) := by
    intro j hj
    induction j with
    | zero => exact hx 0 (Nat.zero_le _)
    | succ j ih =>
      have hz := ih (Nat.le_of_succ_le hj)
      have hfil := sys.filtration.mono (hmono j.le_succ)
      exact (hz.mono hfil le_rfl).add (((hme j hj hz).mono hfil le_rfl).smul
        (((sys.brownian_adapted i) _).sub ((sys.brownian_adapted i).measurable_le (hmono j.le_succ))))
  have hb (j : ℕ) (hj : j < l) (ω : Ω) : |b j ω|^(k+2) ≤ (C*g j)*statePower (k+2) (Z j ω) := by
    by_cases h : meshNear (X j ω) (Z j ω)
    · simp only [b,ite_eq_left h]
      apply (growth j hj ω).trans
      simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left (statePower_near (q := k+2) h) (hg j hj)
    · simp only [b,ite_eq_right h,abs_zero,zero_pow (by omega : k+2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (by dsimp [C,meshStateFactor]; positivity) (hg j hj))
        (zero_le_one.trans (statePower_one_le _ _))
  have est := sys.state_mesh_moment i k even l hh hh' Z b (fun j => C*g j) hmZ
    (fun j hj => hme _ hj (hmZ _ hj.le)) (fun _ _ _ => rfl) hb initial
  convert est using 4 <;> try rfl
  rw [← mul_sum]; ring

end SignalDiffusion
