module

public import SpectralEntropy.Horizon
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

open scoped BigOperators ENNReal
open Set Finset MeasureTheory Filter Function
namespace SpectralEntropy.Measure
noncomputable section
section Atoms

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (μ : Measure α) [IsProbabilityMeasure μ]

local instance : DecidableEq α := Classical.decEq α

def atomSet : Set α := {z | 0 < μ {z}}

theorem atom_superlevel_finite (e : ℝ≥0∞) (he : 0 < e) :
    Set.Finite {z : α | e ≤ μ {z}} := by
  apply Measure.finite_const_le_meas_of_disjoint_iUnion μ he (fun z => MeasurableSet.singleton z)
  · intro i j hij
    simpa using hij
  · exact measure_ne_top μ _

theorem atom_countable : (atomSet μ).Countable := by
  apply Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
    (fun z => MeasurableSet.singleton z)
  · intro i j hij
    simpa using hij
  · exact measure_ne_top μ _

theorem atom_measurable : MeasurableSet (atomSet μ) := (atom_countable μ).measurableSet

/-- Any nonempty remainder of positive atoms has a maximum weight:
the atoms at least as heavy as one chosen positive pivot are finite. -/
theorem exists_heaviest (s : Finset α) (hex : ∃ z, z ∉ s ∧ 0 < μ {z}) :
    ∃ z, z ∉ s ∧ 0 < μ {z} ∧ ∀ y, y ∉ s → μ {y} ≤ μ {z} := by
  obtain ⟨z,hz,hzpos⟩ := hex
  let f := ((atom_superlevel_finite μ (μ {z}) hzpos).toFinset).filter (fun y => y ∉ s)
  have hzmem : z ∈ f := by simp [f,hz]
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image f (fun y => μ {y}) ⟨z,hzmem⟩
  have hw' : μ {z} ≤ μ {w} ∧ w ∉ s := by simpa [f] using hw
  refine ⟨w,hw'.2,hzpos.trans_le hw'.1,?_⟩
  intro y hy
  by_cases h : μ {z} ≤ μ {y}
  · exact hmax y (by simp [f,hy,h])
  · exact (le_of_not_ge h).trans hw'.1

def nextAtom (s : Finset α) : Option α := by
  classical
  exact if h : ∃ z, z ∉ s ∧ 0 < μ {z} then some (Classical.choose (exists_heaviest μ s h)) else none

theorem nextAtom_spec (s : Finset α) :
    match nextAtom μ s with
    | none => ∀ z, z ∉ s → μ {z} = 0
    | some z => z ∉ s ∧ 0 < μ {z} ∧ ∀ y, y ∉ s → μ {y} ≤ μ {z} := by
  classical
  unfold nextAtom
  by_cases h : ∃ z, z ∉ s ∧ 0 < μ {z}
  · rw [dite_eq_left h]
    exact Classical.choose_spec (exists_heaviest μ s h)
  · rw [dite_eq_right h]
    intro z hz
    exact le_antisymm (not_lt.mp fun hp => h ⟨z,hz,hp⟩) bot_le

def picked : ℕ → Finset α
  | 0 => ∅
  | n+1 => match nextAtom μ (picked n) with
    | none => picked n
    | some z => insert z (picked n)

def pick (n : ℕ) : Option α := nextAtom μ (picked μ n)
def pickMass (n : ℕ) : ℝ≥0∞ := match pick μ n with
  | none => 0
  | some z => μ {z}

theorem picked_step (n : ℕ) :
    picked μ (n+1) = match pick μ n with
    | none => picked μ n
    | some z => insert z (picked μ n) := rfl

theorem picked_mono : Monotone (picked μ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [picked_step]
  cases pick μ n with
  | none => exact le_rfl
  | some z => exact Finset.subset_insert z _

theorem pick_spec (n : ℕ) :
    match pick μ n with
    | none => ∀ z, z ∉ picked μ n → μ {z} = 0
    | some z => z ∉ picked μ n ∧ 0 < μ {z} ∧ ∀ y, y ∉ picked μ n → μ {y} ≤ μ {z} :=
  nextAtom_spec μ (picked μ n)

theorem picked_iff (n : ℕ) (z : α) :
    z ∈ picked μ n ↔ ∃ j < n, pick μ j = some z := by
  induction n with
  | zero => simp [picked]
  | succ n ih =>
    rw [picked_step]
    cases h : pick μ n with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨j,hj,hp⟩
        exact ⟨j,by omega,hp⟩
      · rintro ⟨j,hj,hp⟩
        have hne : j ≠ n := by rintro rfl; simp [h] at hp
        exact ⟨j,by omega,hp⟩
    | some y =>
      simp only [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨j,hj,hp⟩)
        · exact ⟨n,by omega,h⟩
        · exact ⟨j,by omega,hp⟩
      · rintro ⟨j,hj,hp⟩
        by_cases hEq : j = n
        · subst j
          left
          simpa [h] using hp.symm
        · right
          exact ⟨j,by omega,hp⟩

theorem pick_positive {n : ℕ} {z : α} (h : pick μ n = some z) : 0 < μ {z} := by
  have hs := pick_spec μ n
  rw [h] at hs
  exact hs.2.1

theorem pick_unique {i j : ℕ} {z : α} (hi : pick μ i = some z) (hj : pick μ j = some z) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hs := pick_spec μ j
    rw [hj] at hs
    exact (hs.1 ((picked_iff μ j z).mpr ⟨i,h,hi⟩)).elim
  · exact h
  · have hs := pick_spec μ i
    rw [hi] at hs
    exact (hs.1 ((picked_iff μ i z).mpr ⟨j,h,hj⟩)).elim

theorem pick_dominates (n : ℕ) (z : α) (hz : z ∉ picked μ n) :
    μ {z} ≤ pickMass μ n := by
  have h := pick_spec μ n
  unfold pickMass
  cases hp : pick μ n with
  | none =>
    rw [hp] at h
    exact le_of_eq (h z hz)
  | some y =>
    rw [hp] at h
    exact h.2.2 z hz

theorem pickMass_antitone : Antitone (pickMass μ) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · unfold pickMass
    cases h : pick μ j with
    | none => exact bot_le
    | some z =>
      have hn : z ∉ picked μ i := by
        intro hz
        obtain ⟨l,hl,hlp⟩ := (picked_iff μ i z).mp hz
        have he := pick_unique μ hlp h
        omega
      exact pick_dominates μ i z hn

theorem pick_exhausts (z : α) (hz : 0 < μ {z}) :
    ∃ n, pick μ n = some z := by
  by_contra h
  have hznot (n : ℕ) : z ∉ picked μ n := by
    intro hm
    obtain ⟨j,_,hj⟩ := (picked_iff μ n z).mp hm
    exact h ⟨j,hj⟩
  let f := (atom_superlevel_finite μ (μ {z}) hz).toFinset
  have hstep (n : ℕ) : ∃ y, pick μ n = some y ∧ y ∉ picked μ n ∧ y ∈ f := by
    have hs := pick_spec μ n
    cases hp : pick μ n with
    | none =>
      rw [hp] at hs
      exact (hz.ne' (hs z (hznot n))).elim
    | some y =>
      rw [hp] at hs
      exact ⟨y,rfl,hs.1,by simpa [f] using hs.2.2 z (hznot n)⟩
  have hc (n : ℕ) : (picked μ n).card = n ∧ picked μ n ⊆ f := by
    induction n with
    | zero => simp [picked]
    | succ n ih =>
      obtain ⟨y,hy,hyn,hym⟩ := hstep n
      rw [picked_step,hy]
      exact ⟨by rw [Finset.card_insert_of_notMem hyn,ih.1],Finset.insert_subset hym ih.2⟩
  have hbad := Finset.card_le_card (hc (f.card+1)).2
  rw [(hc (f.card+1)).1] at hbad
  omega

def pickSet (n : ℕ) : Set α := match pick μ n with
  | none => ∅
  | some z => {z}

def atomMass : ℝ := (μ (atomSet μ)).toReal
def weight (n : ℕ) : ℝ := (pickMass μ n).toReal
def point (base : α) (n : ℕ) : α := (pick μ n).getD base

theorem pickSet_measurable (n : ℕ) : MeasurableSet (pickSet μ n) := by
  unfold pickSet
  cases pick μ n <;> simp

theorem pickSet_disjoint : Pairwise (Disjoint on pickSet μ) := by
  intro i j hij
  change Disjoint (pickSet μ i) (pickSet μ j)
  unfold pickSet
  cases hi : pick μ i with
  | none => simp
  | some x =>
    cases hj : pick μ j with
    | none => simp
    | some y =>
      apply Set.disjoint_singleton.mpr
      intro h
      subst y
      exact hij (pick_unique μ hi hj)

theorem pickSet_union : (⋃ n, pickSet μ n) = atomSet μ := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    unfold pickSet at hn
    cases hp : pick μ n with
    | none => simp [hp] at hn
    | some y =>
      have h : z = y := by simpa [hp] using hn
      subst y
      exact pick_positive μ hp
  · intro hz
    obtain ⟨n,hn⟩ := pick_exhausts μ z hz
    exact Set.mem_iUnion.mpr ⟨n,by simp [pickSet,hn]⟩

theorem pickSet_mass (n : ℕ) : μ (pickSet μ n) = pickMass μ n := by
  unfold pickSet pickMass
  cases pick μ n <;> simp

theorem pickMass_ne_top (n : ℕ) : pickMass μ n ≠ ∞ := by
  rw [← pickSet_mass]
  exact measure_ne_top μ _

theorem weight_nonneg (n : ℕ) : 0 ≤ weight μ n := ENNReal.toReal_nonneg

theorem weight_antitone : Antitone (weight μ) := by
  intro i j hij
  exact ENNReal.toReal_mono (pickMass_ne_top μ i) (pickMass_antitone μ hij)

theorem weight_hasSum : HasSum (weight μ) (atomMass μ) := by
  have h := measure_iUnion (μ := μ) (pickSet_disjoint μ) (pickSet_measurable μ)
  rw [pickSet_union] at h
  simp_rw [pickSet_mass] at h
  have hfinite : ∑' n, pickMass μ n ≠ ∞ := by rw [← h]; exact measure_ne_top μ _
  have hs := ENNReal.summable_toReal hfinite
  have hsum := ENNReal.tsum_toReal_eq (pickMass_ne_top μ)
  rw [← h] at hsum
  change HasSum (fun n => (pickMass μ n).toReal) (μ (atomSet μ)).toReal
  rw [hsum]
  exact hs.hasSum

theorem weight_eq_mass_of_pos (base : α) (n : ℕ) (h : 0 < weight μ n) :
    weight μ n = (μ {point μ base n}).toReal ∧ 0 < μ {point μ base n} := by
  unfold weight pickMass at h ⊢
  unfold point
  cases hp : pick μ n with
  | none => simp [hp] at h
  | some z => exact ⟨rfl,pick_positive μ hp⟩

theorem weight_points_unique (base : α) (i j : ℕ)
    (hi : 0 < weight μ i) (hj : 0 < weight μ j)
    (heq : point μ base i = point μ base j) : i = j := by
  unfold point at heq
  unfold weight pickMass at hi hj
  cases hi' : pick μ i with
  | none => simp [hi'] at hi
  | some x =>
    cases hj' : pick μ j with
    | none => simp [hj'] at hj
    | some y =>
      have hxy : x = y := by simpa [hi',hj'] using heq
      subst y
      exact pick_unique μ hi' hj'

theorem atom_restrict_sum (base : α) :
    μ.restrict (atomSet μ) = Measure.sum (fun n => ENNReal.ofReal (weight μ n) • Measure.dirac (point μ base n)) := by
  rw [← pickSet_union μ, Measure.restrict_iUnion (pickSet_disjoint μ) (pickSet_measurable μ)]
  congr 1
  funext n
  rw [weight,ENNReal.ofReal_toReal (pickMass_ne_top μ n)]
  unfold pickMass pickSet point
  cases hp : pick μ n with
  | none => simp
  | some z => simp

def remainder : Measure α := μ.restrict (atomSet μ)ᶜ

omit [IsProbabilityMeasure μ] in
theorem remainder_null_singleton (z : α) : remainder μ {z} = 0 := by
  unfold remainder
  rw [Measure.restrict_apply (MeasurableSet.singleton z)]
  by_cases hz : z ∈ atomSet μ
  · have he : ({z} : Set α) ∩ (atomSet μ)ᶜ = ∅ := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_empty_iff_false,
        iff_false,not_and]
      rintro rfl
      exact not_not.mpr hz
    rw [he,measure_empty]
  · have hp : μ {z} = 0 := le_antisymm (not_lt.mp hz) bot_le
    exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hp) bot_le

theorem remainder_mass :
    remainder μ Set.univ = ENNReal.ofReal (1-atomMass μ) := by
  have h := Measure.restrict_add_restrict_compl (μ := μ) (atom_measurable μ)
  have hv := congrArg (fun ν : Measure α => ν Set.univ) h
  rw [add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hv
  change μ (atomSet μ) + remainder μ Set.univ = μ Set.univ at hv
  rw [show μ Set.univ = 1 from measure_univ] at hv
  have hfin : remainder μ Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ _) (show remainder μ Set.univ ≤ μ Set.univ from Measure.restrict_le_self _)
  have hreal := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add (measure_ne_top μ _) hfin, ENNReal.toReal_one] at hreal
  have he : (remainder μ Set.univ).toReal = 1-atomMass μ := by unfold atomMass; linarith
  rw [← he,ENNReal.ofReal_toReal hfin]

theorem atomic_decomposition (base : α) :
    μ = Measure.sum (fun n => ENNReal.ofReal (weight μ n) • Measure.dirac (point μ base n)) + remainder μ := by
  rw [← atom_restrict_sum μ base]
  exact (Measure.restrict_add_restrict_compl (μ := μ) (atom_measurable μ)).symm

omit [MeasurableSingletonClass α] in
theorem atomMass_le_one : atomMass μ ≤ 1 := by
  unfold atomMass
  have h : μ (atomSet μ) ≤ 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_mono (Set.subset_univ _)
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞) h

theorem normalized_remainder (base : α) :
    ∃ σ : Measure α, IsProbabilityMeasure σ ∧
      remainder μ = ENNReal.ofReal (1-atomMass μ) • σ ∧
      (atomMass μ < 1 → ∀ z, σ {z} = 0) := by
  let c := ENNReal.ofReal (1-atomMass μ)
  have hmass : remainder μ Set.univ = c := remainder_mass μ
  by_cases hc : c = 0
  · have hz := Measure.measure_univ_eq_zero.mp (hmass.trans hc)
    refine ⟨Measure.dirac base,inferInstance,?_,?_⟩
    · change remainder μ = c • Measure.dirac base
      rw [hz,hc,zero_smul]
    · intro hp
      have hpos : 0 < c := ENNReal.ofReal_pos.mpr (by linarith)
      exact (hpos.ne' hc).elim
  · have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
    let σ := c⁻¹ • remainder μ
    have hσ : IsProbabilityMeasure σ := ⟨by
      change (c⁻¹ • remainder μ) Set.univ = 1
      rw [smul_apply,smul_eq_mul,hmass,ENNReal.inv_mul_cancel hc hct]⟩
    refine ⟨σ,hσ,?_,?_⟩
    · change remainder μ = c • (c⁻¹ • remainder μ)
      rw [smul_smul, ENNReal.mul_inv_cancel hc hct,one_smul]
    · intro _ z
      change (c⁻¹ • remainder μ) {z} = 0
      rw [smul_apply,smul_eq_mul,remainder_null_singleton,mul_zero]

/-- The sorted representation is carried through any measurable phase map. -/
theorem mapped_decomposition (base : α) (φ : α → ℝ) (hφ : Measurable φ)
    (σ : Measure α) (hσ : remainder μ = ENNReal.ofReal (1-atomMass μ) • σ) :
    μ.map φ = SpectralEntropy.Composition.atomic (weight μ) (fun n => φ (point μ base n)) +
      ENNReal.ofReal (1-atomMass μ) • σ.map φ := by
  have hdec := atomic_decomposition μ base
  conv_lhs => rw [hdec,hσ, Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.sum_apply _ (hφ hs)]
  unfold SpectralEntropy.Composition.atomic
  rw [Measure.sum_apply _ hs]
  congr 1
  funext n
  simp only [smul_apply,smul_eq_mul]
  rw [Measure.dirac_apply' _ (hφ hs),Measure.dirac_apply' _ hs]
  rfl

end Atoms

/-- The unit circle as a Borel subspace of the complex plane. -/
abbrev UnitCircle := {z : ℂ // ‖z‖ = 1}

def circleBase : UnitCircle := ⟨1,by simp⟩
def circlePhase (z : UnitCircle) : ℝ := Complex.arg z.val

theorem circlePhase_measurable : Measurable circlePhase :=
  Complex.measurable_arg.comp measurable_subtype_coe

theorem circlePhase_exp (z : UnitCircle) :
    Complex.exp ((circlePhase z : ℂ)*Complex.I) = z.val := by
  have h := Complex.norm_mul_exp_arg_mul_I z.val
  rw [z.property,Complex.ofReal_one,one_mul] at h
  exact h

theorem circlePhase_injective : Function.Injective circlePhase := by
  intro z w h
  apply Subtype.ext
  rw [← circlePhase_exp z,← circlePhase_exp w,h]

theorem circle_character_real (z : UnitCircle) (n : ℕ) :
    (z.val^n).re = Real.cos ((n:ℝ)*circlePhase z) := by
  rw [← circlePhase_exp z,← Complex.exp_nat_mul]
  have h : (n:ℂ)*((circlePhase z:ℂ)*Complex.I) =
      (((n:ℝ)*circlePhase z:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [h,Complex.exp_ofReal_mul_I_re]

def circleFourier (μ : Measure UnitCircle) (n : ℕ) : ℂ :=
  ∫ z, z.val^n ∂μ

theorem circle_character_integrable (μ : Measure UnitCircle) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun z : UnitCircle => z.val^n) μ := by
  apply (integrable_const (1:ℝ) (μ := μ)).mono (measurable_subtype_coe.pow_const n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by simp [norm_pow,z.property]

theorem circle_fourier_real (μ : Measure UnitCircle) [IsProbabilityMeasure μ] (n : ℕ) :
    (circleFourier μ n).re = ∫ t, Real.cos ((n:ℝ)*t) ∂μ.map circlePhase := by
  have hf := circle_character_integrable μ n
  unfold circleFourier
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.cos ((n:ℝ)*t)) (μ.map circlePhase) :=
    (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [integral_map circlePhase_measurable.aemeasurable hm]
  have h := integral_re hf
  change (∫ z, (z.val^n).re ∂μ) = (∫ z, z.val^n ∂μ).re at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => circle_character_real z n)

theorem circle_phase_mixture (μ : Measure UnitCircle) [IsProbabilityMeasure μ] :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧
      (atomMass μ < 1 → ∀ t, σ {t} = 0) ∧
      ∀ n : ℕ, (circleFourier μ n).re =
        (∑' i, weight μ i * Real.cos ((n:ℝ)*circlePhase (point μ circleBase i))) +
        (1-atomMass μ)* ∫ t, Real.cos ((n:ℝ)*t) ∂σ := by
  obtain ⟨ν,hν,hrem,hnull⟩ := normalized_remainder μ circleBase
  let : IsProbabilityMeasure ν := hν
  let σ := ν.map circlePhase
  have hσ : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff circlePhase_measurable.aemeasurable).2 hν
  let : IsProbabilityMeasure σ := hσ
  refine ⟨σ,hσ,?_,?_⟩
  · intro hp t
    change ν.map circlePhase {t} = 0
    rw [Measure.map_apply circlePhase_measurable (MeasurableSet.singleton t)]
    by_cases ht : ∃ z, circlePhase z = t
    · obtain ⟨z,hz⟩ := ht
      have he : circlePhase ⁻¹' {t} = {z} := by
        ext y
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        rw [← hz]
        exact circlePhase_injective.eq_iff
      rw [he,hnull hp z]
    · have he : circlePhase ⁻¹' {t} = ∅ := by
        ext z
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
        exact fun h => ht ⟨z,h⟩
      rw [he,measure_empty]
  · intro n
    rw [circle_fourier_real, mapped_decomposition μ circleBase circlePhase circlePhase_measurable ν hrem]
    let A := SpectralEntropy.Composition.atomic (weight μ) (fun i => circlePhase (point μ circleBase i))
    have hA : IsFiniteMeasure A := ⟨by
      rw [SpectralEntropy.Composition.atomic_mass _ _ (weight_nonneg μ) (atomMass μ) (weight_hasSum μ)]
      exact ENNReal.ofReal_lt_top⟩
    have hR : IsFiniteMeasure (ENNReal.ofReal (1-atomMass μ) • σ) := ⟨by
      rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact ENNReal.ofReal_lt_top⟩
    rw [integral_add_measure (SpectralEntropy.Composition.cos_integrable A n)
      (SpectralEntropy.Composition.cos_integrable (ENNReal.ofReal (1-atomMass μ) • σ) n),
      SpectralEntropy.Composition.atomic_integral _ _ (weight_nonneg μ),integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (atomMass_le_one μ)),smul_eq_mul]

section Entropy
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (μ : Measure α) [IsProbabilityMeasure μ]

def entropyTerm (p w : ℝ) : ℝ := -(w/p)*Real.log (w/p)

/-- Intrinsic extended-real conditional Shannon entropy over distinct atoms. -/
def atomicEntropy : ℝ≥0∞ :=
  ∑' z : atomSet μ, ENNReal.ofReal (entropyTerm (atomMass μ) (μ {z.val}).toReal)

theorem weight_le_atomMass (n : ℕ) : weight μ n ≤ atomMass μ := by
  have hs := weight_hasSum μ
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun i _ => weight_nonneg μ i)

theorem entropyTerm_nonneg (p w : ℝ) (hp : 0 < p) (hw : 0 ≤ w) (hwp : w ≤ p) :
    0 ≤ entropyTerm p w := by
  unfold entropyTerm
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact neg_nonpos.mpr (div_nonneg hw hp.le)
  · exact Real.log_nonpos (div_nonneg hw hp.le) ((div_le_one hp).mpr hwp)

def atomEquiv (base : α) :
    {n : ℕ // 0 < weight μ n} ≃ atomSet μ := by
  let f : {n : ℕ // 0 < weight μ n} → atomSet μ :=
    fun n => ⟨point μ base n.val,(weight_eq_mass_of_pos μ base n.val n.property).2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j hij
    apply Subtype.ext
    exact weight_points_unique μ base i.val j.val i.property j.property (congrArg Subtype.val hij)
  · intro z
    obtain ⟨n,hn⟩ := pick_exhausts μ z.val z.property
    have hp : 0 < weight μ n := by
      unfold weight pickMass
      rw [hn]
      exact ENNReal.toReal_pos z.property.ne' (measure_ne_top μ _)
    refine ⟨⟨n,hp⟩,?_⟩
    apply Subtype.ext
    simp [f,point,hn]

theorem entropy_enum (base : α) :
    atomicEntropy μ = ∑' n, ENNReal.ofReal (entropyTerm (atomMass μ) (weight μ n)) := by
  let f := fun z : atomSet μ => ENNReal.ofReal (entropyTerm (atomMass μ) (μ {z.val}).toReal)
  let g := fun n : ℕ => ENNReal.ofReal (entropyTerm (atomMass μ) (weight μ n))
  have he := (atomEquiv μ base).tsum_eq f
  have heq (n : {n : ℕ // 0 < weight μ n}) : f (atomEquiv μ base n) = g n.val := by
    change ENNReal.ofReal (entropyTerm (atomMass μ) (μ {point μ base n.val}).toReal) = _
    rw [← (weight_eq_mass_of_pos μ base n.val n.property).1]
  simp_rw [heq] at he
  change (∑' n : {n : ℕ // 0 < weight μ n}, g n.val) = atomicEntropy μ at he
  have hsub := _root_.tsum_subtype {n : ℕ | 0 < weight μ n} g
  change (∑' n : {n : ℕ // 0 < weight μ n}, g n.val) =
    ∑' n, {n : ℕ | 0 < weight μ n}.indicator g n at hsub
  rw [hsub] at he
  have hI : {n : ℕ | 0 < weight μ n}.indicator g = g := by
    funext n
    by_cases hn : 0 < weight μ n
    · exact Set.indicator_of_mem hn _
    · have hz : weight μ n = 0 := le_antisymm (le_of_not_gt hn) (weight_nonneg μ n)
      have hz' : n ∉ {n : ℕ | 0 < weight μ n} := hn
      rw [Set.indicator_of_notMem hz']
      simp [g,entropyTerm,hz]
  rw [hI] at he
  exact he.symm

theorem entropy_finite_bridge (base : α) (hp : 0 < atomMass μ) (he : atomicEntropy μ ≠ ∞) :
    Summable (fun n => -(weight μ n * Real.log (weight μ n/atomMass μ))) ∧
    (atomicEntropy μ).toReal = SpectralEntropy.Composition.hweight (weight μ) (atomMass μ)/atomMass μ := by
  let p := atomMass μ
  let f := fun n => entropyTerm p (weight μ n)
  have hf (n : ℕ) : 0 ≤ f n := entropyTerm_nonneg p (weight μ n) hp (weight_nonneg μ n) (weight_le_atomMass μ n)
  have henum : atomicEntropy μ = ∑' n, ENNReal.ofReal (f n) := entropy_enum μ base
  rw [henum] at he
  have hs := ENNReal.summable_toReal he
  simp_rw [ENNReal.toReal_ofReal (hf _)] at hs
  have hEq (n : ℕ) : f n * p = -(weight μ n * Real.log (weight μ n/p)) := by
    unfold f entropyTerm
    field_simp [show p ≠ 0 from hp.ne']
  have hw := hs.mul_right p
  simp_rw [hEq] at hw
  refine ⟨hw,?_⟩
  rw [henum,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hf _)]
  change (∑' n, f n) = SpectralEntropy.Composition.hweight (weight μ) p/p
  unfold SpectralEntropy.Composition.hweight
  simp_rw [← hEq]
  rw [tsum_mul_right, mul_div_cancel_right₀ _ hp.ne']

end Entropy

/-- The manuscript's lower-bound order on an arbitrary Borel unit-circle probability
measure, with its actual point-mass total and intrinsic extended entropy.
This result includes the infinite-entropy case and a uniform T₀. -/
theorem circle_uniform_entropy_lower (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ (μ : Measure UnitCircle), IsProbabilityMeasure μ → atomMass μ = p →
      (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) →
      ENNReal.ofReal (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+SpectralEntropy.Composition.D (SpectralEntropy.Horizon.horizonX T))
        -SpectralEntropy.Horizon.lowerError a p/p) ≤ atomicEntropy μ := by
  obtain ⟨T₀,hT₀⟩ := SpectralEntropy.Horizon.uniform_horizon_entropy_lower a p ha hap hp
  refine ⟨T₀,?_⟩
  intro T hT μ hμ hpμ hF
  let : IsProbabilityMeasure μ := hμ
  by_cases hinf : atomicEntropy μ = ∞
  · rw [hinf]
    exact le_top
  · obtain ⟨hs,he⟩ := entropy_finite_bridge μ circleBase (by rw [hpμ]; linarith) hinf
    rw [hpμ] at hs he
    obtain ⟨σ,hσ,_,hmix⟩ := circle_phase_mixture μ
    have hcos (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ T) :
        (∑' i, weight μ i * Real.cos ((n:ℝ)*circlePhase (point μ circleBase i))) +
        (1-p)*∫ t, Real.cos ((n:ℝ)*t) ∂σ ≤ a := by
      rw [hpμ] at hmix
      rw [← hmix n]
      exact (Complex.re_le_norm _).trans (hF n h1 h2)
    have hmass := weight_hasSum μ
    rw [hpμ] at hmass
    have h := hT₀ T hT (weight μ) (fun i => circlePhase (point μ circleBase i))
      (weight_nonneg μ) (weight_antitone μ) hmass hs σ hσ hcos
    rw [← he] at h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hinf)

/-- The full admissible entropy set, with exact atomic mass, and its infimum. -/
def admissibleEntropies (T : ℕ) (a p : ℝ) : Set ℝ≥0∞ :=
  {h | ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧ h = atomicEntropy μ}

def entropyInfimum (T : ℕ) (a p : ℝ) : ℝ≥0∞ := sInf (admissibleEntropies T a p)

theorem circle_infimum_lower (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ENNReal.ofReal (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+SpectralEntropy.Composition.D (SpectralEntropy.Horizon.horizonX T))
        -SpectralEntropy.Horizon.lowerError a p/p) ≤ entropyInfimum T a p := by
  obtain ⟨T₀,hT₀⟩ := circle_uniform_entropy_lower a p ha hap hp
  refine ⟨T₀,?_⟩
  intro T hT
  apply le_sInf
  rintro h ⟨μ,hμ,hm,hF,rfl⟩
  exact hT₀ T hT μ hμ hm hF

def finiteAdmissibleEntropies (T : ℕ) (a p : ℝ) : Set ℝ≥0∞ :=
  {h | ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
    (atomSet μ).Finite ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧ h = atomicEntropy μ}

theorem finite_circle_infimum_lower (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ENNReal.ofReal (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+SpectralEntropy.Composition.D (SpectralEntropy.Horizon.horizonX T))
        -SpectralEntropy.Horizon.lowerError a p/p) ≤ sInf (finiteAdmissibleEntropies T a p) := by
  obtain ⟨T₀,hT₀⟩ := circle_uniform_entropy_lower a p ha hap hp
  refine ⟨T₀,?_⟩
  intro T hT
  apply le_sInf
  rintro h ⟨μ,hμ,hm,_,hF,rfl⟩
  exact hT₀ T hT μ hμ hm hF

#print axioms atom_superlevel_finite
#print axioms atom_countable
#print axioms atom_measurable
#print axioms exists_heaviest
#print axioms nextAtom_spec
#print axioms picked_step
#print axioms picked_mono
#print axioms pick_spec
#print axioms picked_iff
#print axioms pick_positive
#print axioms pick_unique
#print axioms pick_dominates
#print axioms pickMass_antitone
#print axioms pick_exhausts
#print axioms pickSet_measurable
#print axioms pickSet_disjoint
#print axioms pickSet_union
#print axioms pickSet_mass
#print axioms pickMass_ne_top
#print axioms weight_nonneg
#print axioms weight_antitone
#print axioms weight_hasSum
#print axioms weight_eq_mass_of_pos
#print axioms weight_points_unique
#print axioms atom_restrict_sum
#print axioms remainder_null_singleton
#print axioms remainder_mass
#print axioms atomic_decomposition
#print axioms atomMass_le_one
#print axioms normalized_remainder
#print axioms mapped_decomposition
#print axioms circlePhase_measurable
#print axioms circlePhase_exp
#print axioms circlePhase_injective
#print axioms circle_character_real
#print axioms circle_character_integrable
#print axioms circle_fourier_real
#print axioms circle_phase_mixture
#print axioms weight_le_atomMass
#print axioms entropyTerm_nonneg
#print axioms entropy_enum
#print axioms entropy_finite_bridge
#print axioms circle_uniform_entropy_lower
#print axioms circle_infimum_lower
#print axioms finite_circle_infimum_lower

end
end SpectralEntropy.Measure
