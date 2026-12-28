module

public import SpectralEntropy.Measure
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

open scoped ENNReal BigOperators
open Set Finset MeasureTheory ProbabilityTheory Filter Function
open SpectralEntropy.Measure

namespace SpectralEntropy.Upper
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def circleMap (t : AddCircle (1 : ℝ)) : UnitCircle :=
  ⟨(AddCircle.toCircle t : ℂ), Circle.norm_coe _⟩

theorem circleMap_measurable : Measurable circleMap := by
  apply Continuous.measurable
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).subtype_mk _

theorem circleMap_injective : Injective circleMap := by
  intro t s h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  exact congrArg (fun z : UnitCircle => z.val) h

def haar : Measure UnitCircle := (AddCircle.haarAddCircle (T := 1)).map circleMap

instance haar_probability : IsProbabilityMeasure haar :=
  (Measure.isProbabilityMeasure_map_iff circleMap_measurable.aemeasurable).2 inferInstance

theorem haar_null_singleton (z : UnitCircle) : haar {z} = 0 := by
  unfold haar
  rw [Measure.map_apply circleMap_measurable (MeasurableSet.singleton _)]
  by_cases h : ∃ t, circleMap t = z
  · obtain ⟨t,rfl⟩ := h
    have he : circleMap ⁻¹' {circleMap t} = {t} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact circleMap_injective.eq_iff
    rw [he, measure_singleton]
  · have he : circleMap ⁻¹' {z} = ∅ := by
      ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact ⟨fun hs => h ⟨s,hs⟩,False.elim⟩
    rw [he, measure_empty]

instance haar_null : NullSingletonClass haar := ⟨haar_null_singleton⟩

theorem circleMap_character (n : ℕ) (t : AddCircle (1 : ℝ)) :
    (circleMap t).val ^ n = fourier (n : ℤ) t := by
  change (AddCircle.toCircle t : ℂ)^n = _
  rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem haar_fourier_zero (n : ℕ) (hn : 0 < n) : circleFourier haar n = 0 := by
  unfold circleFourier haar
  rw [integral_map circleMap_measurable.aemeasurable
    (measurable_subtype_coe.pow_const n).aestronglyMeasurable]
  simp_rw [circleMap_character]
  exact integral_eq_zero_of_add_right_eq_neg
    (fourier_add_half_inv_index (by exact_mod_cast hn.ne') (by norm_num : 0 < (1:ℝ)))

def sampleMeasure (M : ℕ) : Measure (Fin M → UnitCircle) :=
  Measure.pi (fun _ : Fin M => haar)

instance samples_probability (M : ℕ) : IsProbabilityMeasure (sampleMeasure M) := by
  unfold sampleMeasure
  infer_instance

theorem coord_map (M : ℕ) (i : Fin M) :
    (sampleMeasure M).map (fun s => s i) = haar :=
  (measurePreserving_eval (fun _ : Fin M => haar) i).map_eq

theorem samples_distinct (M : ℕ) :
    ∀ᵐ s ∂sampleMeasure M, Injective s ∧ ∀ i, s i ≠ circleBase := by
  have hi : iIndepFun (fun i : Fin M => fun s : Fin M → UnitCircle => s i)
      (sampleMeasure M) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hn (i j : Fin M) (hij : i ≠ j) :
      ∀ᵐ s ∂sampleMeasure M, s i ≠ s j := by
    have hm₁ : Measurable (fun s : Fin M → UnitCircle => s i) := measurable_pi_apply i
    have hm₂ : Measurable (fun s : Fin M → UnitCircle => s j) := measurable_pi_apply j
    have hmap := (hi.indepFun hij).map_prod_eq_prod_map_map
      hm₁.aemeasurable hm₂.aemeasurable
    rw [coord_map, coord_map] at hmap
    have hmeas : MeasurableSet {z : UnitCircle × UnitCircle | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have h : ∀ᵐ z ∂haar.prod haar, z.1 ≠ z.2 := by
      rw [Measure.ae_prod_iff_ae_ae hmeas]
      exact ae_of_all _ fun z => (haar.ae_ne z).mono fun w hw => Ne.symm hw
    rw [← hmap, ae_map_iff (hm₁.prodMk hm₂).aemeasurable hmeas] at h
    exact h
  have hv : ∀ᵐ s ∂sampleMeasure M, ∀ i : Fin M, s i ≠ circleBase := by
    rw [ae_all_iff]
    intro i
    have hm := (ae_map_iff (measurable_pi_apply i).aemeasurable
      (MeasurableSet.singleton circleBase).compl (μ := sampleMeasure M))
    rw [coord_map] at hm
    exact hm.mp (haar.ae_ne circleBase)
  have hw : ∀ᵐ s ∂sampleMeasure M, ∀ i j : Fin M, i ≠ j → s i ≠ s j := by
    simp only [ae_all_iff]
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using hn i j hij
  filter_upwards [hv,hw] with s hs ht
  exact ⟨fun i j h => by_contra fun hij => ht i j hij h,hs⟩

/-- One-sided Hoeffding at the precise threshold for a single coordinate. -/
theorem coordinate_tail (M : ℕ) (hM : 0 < M) (g : UnitCircle → ℝ)
    (hg : Measurable g) (hb : ∀ z, g z ∈ Icc (-1 : ℝ) 1)
    (hz : ∫ z, g z ∂haar = 0) (x : ℝ) (hx : 0 < x) :
    (sampleMeasure M).real {s | (M:ℝ)/(Real.sqrt 2*x) ≤ ∑ i, g (s i)} ≤
      Real.exp (-(M:ℝ)/(4*x^2)) := by
  have hi : iIndepFun (fun i : Fin M => fun s : Fin M → UnitCircle => g (s i))
      (sampleMeasure M) := iIndepFun_pi (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hsub (i : Fin M) : HasSubgaussianMGF (fun s : Fin M → UnitCircle => g (s i))
      1 (sampleMeasure M) := by
    have he : ∫ s : Fin M → UnitCircle, g (s i) ∂sampleMeasure M = 0 := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
        coord_map, hz]
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hg.comp (measurable_pi_apply i)).aemeasurable (ae_of_all (sampleMeasure M) fun (s : Fin M → UnitCircle) => hb (s i)) he
    convert h using 1 <;> norm_num [Function.comp_def]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => 1) (fun i _ => hsub i)
    (ε := (M:ℝ)/(Real.sqrt 2*x)) (by positivity)
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx' : Real.sqrt 2 ≠ 0 := by positivity
  convert h using 1
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, NNReal.coe_natCast]
  field_simp
  nlinarith [hs]

def coord (n : ℕ) (j : Fin 4) (z : UnitCircle) : ℝ :=
  if j.val = 0 then (z.val^n).re else if j.val = 1 then -(z.val^n).re
  else if j.val = 2 then (z.val^n).im else -(z.val^n).im

theorem coord_measurable (n : ℕ) (j : Fin 4) : Measurable (coord n j) := by
  unfold coord
  split_ifs <;> fun_prop

theorem coord_bounded (n : ℕ) (j : Fin 4) (z : UnitCircle) :
    coord n j z ∈ Icc (-1 : ℝ) 1 := by
  have hn : ‖z.val^n‖ = 1 := by simp [norm_pow,z.property]
  have hr := Complex.abs_re_le_norm (z.val^n)
  have hi := Complex.abs_im_le_norm (z.val^n)
  rw [hn] at hr hi
  have hr' := abs_le.mp hr
  have hi' := abs_le.mp hi
  unfold coord
  split_ifs <;> constructor <;> linarith

theorem coord_centered (n : ℕ) (hn : 0 < n) (j : Fin 4) :
    ∫ z, coord n j z ∂haar = 0 := by
  have hr := Complex.reCLM.integral_comp_comm (circle_character_integrable haar n)
  have hi := Complex.imCLM.integral_comp_comm (circle_character_integrable haar n)
  change (∫ z : UnitCircle, (z.val^n).re ∂haar) =
    (circleFourier haar n).re at hr
  change (∫ z : UnitCircle, (z.val^n).im ∂haar) =
    (circleFourier haar n).im at hi
  rw [haar_fourier_zero n hn] at hr hi
  simp only [Complex.zero_re,Complex.zero_im] at hr hi
  unfold coord
  split_ifs <;> simp [hr,hi,integral_neg]

def bad (M n : ℕ) (x : ℝ) : Set (Fin M → UnitCircle) :=
  {s | (M:ℝ)/x < ‖∑ i, (s i).val^n‖}

theorem bad_subset (M n : ℕ) (x : ℝ) (hx : 0 < x) :
    bad M n x ⊆ ⋃ j : Fin 4,
      {s | (M:ℝ)/(Real.sqrt 2*x) ≤ ∑ i, coord n j (s i)} := by
  intro s hs
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h
  have h0 := h (0:Fin 4)
  have h1 := h (1:Fin 4)
  have h2 := h (2:Fin 4)
  have h3 := h (3:Fin 4)
  norm_num [coord] at h0 h1 h2 h3
  let z : ℂ := ∑ i, (s i).val^n
  have hR : z.re = ∑ i, ((s i).val^n).re := by simp [z, Complex.re_sum]
  have hI : z.im = ∑ i, ((s i).val^n).im := by simp [z, Complex.im_sum]
  rw [← hR] at h0 h1
  rw [← hI] at h2 h3
  let t : ℝ := (M:ℝ)/(Real.sqrt 2*x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hR2 : z.re^2 ≤ t^2 := by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0.le) (by linarith : 0 ≤ (M:ℝ)/(Real.sqrt 2*x)+z.re)]
  have hI2 : z.im^2 ≤ t^2 := by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (by linarith : 0 ≤ (M:ℝ)/(Real.sqrt 2*x)+z.im)]
  have hN : ‖z‖^2 ≤ 2*t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  have hs' : (M:ℝ)/x < ‖z‖ := hs
  have hEq : 2*t^2 = ((M:ℝ)/x)^2 := by
    dsimp [t]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  rw [hEq] at hN
  have hnn : 0 ≤ (M:ℝ)/x := by positivity
  nlinarith [sq_nonneg (‖z‖ - (M:ℝ)/x), mul_pos (sub_pos.mpr hs') (by linarith : 0 < ‖z‖ + (M:ℝ)/x)]

theorem bad_probability (M n : ℕ) (hM : 0 < M) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    (sampleMeasure M).real (bad M n x) ≤ 4 * Real.exp (-(M:ℝ)/(4*x^2)) := by
  calc
    _ ≤ _ := measureReal_mono (bad_subset M n x hx)
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin 4, Real.exp (-(M:ℝ)/(4*x^2)) := by
      exact Finset.sum_le_sum fun j _ =>
        coordinate_tail M hM (coord n j) (coord_measurable n j) (coord_bounded n j)
          (coord_centered n hn j) x hx
    _ = _ := by simp

def tailSize (T : ℕ) (x : ℝ) : ℕ := ⌈4*x^2*Real.log (8*(T:ℝ))⌉₊

theorem tailSize_pos (T : ℕ) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    0 < tailSize T x := by
  unfold tailSize
  apply Nat.ceil_pos.mpr
  have : 1 < 8*(T:ℝ) := by exact_mod_cast (by omega : 1 < 8*T)
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx)) (Real.log_pos this)

theorem tailSize_failure (T : ℕ) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    (T:ℝ)* (4*Real.exp (-(tailSize T x:ℝ)/(4*x^2))) ≤ 1/2 := by
  have hlog : 4*x^2*Real.log (8*(T:ℝ)) ≤ (tailSize T x:ℝ) := Nat.le_ceil _
  have hle : -(tailSize T x:ℝ)/(4*x^2) ≤ -Real.log (8*(T:ℝ)) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*x^2)).mpr
    linarith
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have he := Real.exp_le_exp.mpr hle
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 8*(T:ℝ))] at he
  calc
    _ ≤ (T:ℝ)*(4*(8*(T:ℝ))⁻¹) := by gcongr
    _ = _ := by field_simp; ring

/-- Independent continuous samples, distinct and not the head point, whose
empirical positive-lag Fourier sums satisfy the manuscript's exact bound. -/
theorem random_tail_exists (T : ℕ) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    ∃ s : Fin (tailSize T x) → UnitCircle, Injective s ∧
      (∀ i, s i ≠ circleBase) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ T →
        ‖∑ i, (s i).val^n‖ ≤ (tailSize T x:ℝ)/x := by
  let M := tailSize T x
  let B : Set (Fin M → UnitCircle) := ⋃ j : Fin T, bad M (j.val+1) x
  have hM : 0 < M := tailSize_pos T hT x hx
  have hB : (sampleMeasure M).real B ≤ 1/2 := by
    calc
      _ ≤ ∑ j : Fin T, (sampleMeasure M).real (bad M (j.val+1) x) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin T, 4*Real.exp (-(M:ℝ)/(4*x^2)) := by
        exact Finset.sum_le_sum fun j _ => bad_probability M (j.val+1) hM (by omega) x hx
      _ = (T:ℝ)*(4*Real.exp (-(M:ℝ)/(4*x^2))) := by simp
      _ ≤ _ := tailSize_failure T hT x hx
  by_contra hex
  have hsub : ∀ᵐ s ∂sampleMeasure M, s ∈ B := by
    filter_upwards [samples_distinct M] with s hs
    by_contra hnB
    apply hex
    refine ⟨s,hs.1,hs.2,?_⟩
    intro n hn hnT
    have jlt : n-1 < T := by omega
    have hj : s ∉ bad M ((⟨n-1,jlt⟩ : Fin T).val+1) x :=
      fun h => hnB (Set.mem_iUnion.mpr ⟨_,h⟩)
    have hidx : n-1+1=n := by omega
    simp only [hidx,bad,Set.mem_ofPred_eq,not_lt] at hj
    exact hj
  have hfull : sampleMeasure M B = 1 := by
    exact (mem_ae_iff_prob_eq_one₀ (by
      apply MeasurableSet.nullMeasurableSet
      apply MeasurableSet.iUnion
      intro j
      unfold bad
      exact measurableSet_lt measurable_const (by fun_prop))).mp hsub
  norm_num [Measure.real,hfull] at hB

#print axioms circleMap_measurable
#print axioms circleMap_injective
#print axioms haar_probability
#print axioms haar_null_singleton
#print axioms circleMap_character
#print axioms haar_fourier_zero
#print axioms coord_map
#print axioms samples_distinct
#print axioms coordinate_tail
#print axioms coord_measurable
#print axioms coord_bounded
#print axioms coord_centered
#print axioms bad_subset
#print axioms bad_probability
#print axioms tailSize_pos
#print axioms tailSize_failure
#print axioms random_tail_exists


section FiniteMix
variable {ι : Type*} [Fintype ι]

def finiteMix (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ) : Measure UnitCircle :=
  (∑ i, ENNReal.ofReal (w i) • Measure.dirac (f i)) + ENNReal.ofReal (1-p) • haar

theorem mix_apply (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ) (s : Set UnitCircle)
    (hs : MeasurableSet s) :
    finiteMix f w p s =
      (∑ i, ENNReal.ofReal (w i) * (Measure.dirac (f i)) s) + ENNReal.ofReal (1-p) * haar s := by
  simp [finiteMix,hs,smul_eq_mul]

theorem mix_probability (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = p) (hp : p ≤ 1) :
    IsProbabilityMeasure (finiteMix f w p) := by
  refine ⟨?_⟩
  rw [mix_apply f w p Set.univ MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs,
    ← ENNReal.ofReal_add (by rw [← hs]; exact Finset.sum_nonneg fun i _ => hw i) (by linarith),
    add_sub_cancel, ENNReal.ofReal_one]

theorem mix_singleton (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hf : Injective f) (i : ι) :
    finiteMix f w p {f i} = ENNReal.ofReal (w i) := by
  classical
  rw [mix_apply f w p _ (MeasurableSet.singleton _),haar_null_singleton,mul_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hf.ne hji]
  · simp

theorem mix_singleton_outside (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (z : UnitCircle) (hz : z ∉ Set.range f) :
    finiteMix f w p {z} = 0 := by
  classical
  rw [mix_apply f w p _ (MeasurableSet.singleton _),haar_null_singleton,mul_zero,add_zero]
  apply Finset.sum_eq_zero
  intro i _
  have hi : f i ≠ z := fun h => hz ⟨i,h⟩
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton _),hi]

theorem mix_atoms (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hf : Injective f) (hw : ∀ i, 0 < w i) :
    atomSet (finiteMix f w p) = Set.range f := by
  ext z
  constructor
  · intro hz
    by_contra h
    have he := mix_singleton_outside f w p z h
    change 0 < finiteMix f w p {z} at hz
    rw [he] at hz
    exact (lt_irrefl 0) hz
  · rintro ⟨i,rfl⟩
    change 0 < finiteMix f w p {f i}
    rw [mix_singleton f w p hf]
    exact ENNReal.ofReal_pos.mpr (hw i)

theorem mix_atomMass (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hf : Injective f) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = p) :
    atomMass (finiteMix f w p) = p := by
  classical
  unfold atomMass
  rw [mix_atoms f w p hf hw, mix_apply f w p _ (Set.finite_range f).measurableSet]
  have hz : haar (Set.range f) = 0 :=
    (Set.finite_range f).countable.measure_zero haar
  simp only [hz,mul_zero,add_zero]
  have he (i : ι) : (Measure.dirac (f i)) (Set.range f) = 1 := by
    rw [Measure.dirac_apply' _ (Set.finite_range f).measurableSet]
    simp
  simp_rw [he,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => (hw i).le),hs]

theorem mix_entropy (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hp : 0 < p) (hf : Injective f) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = p) :
    atomicEntropy (finiteMix f w p) =
      ENNReal.ofReal (∑ i, entropyTerm p (w i)) := by
  classical
  have ha := mix_atoms f w p hf hw
  let eqv : ι ≃ atomSet (finiteMix f w p) :=
    Equiv.ofBijective (fun i => ⟨f i, by rw [ha]; exact ⟨i,rfl⟩⟩)
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun z => by
        have hz : z.val ∈ Set.range f := (Set.ext_iff.mp ha z.val).mp z.property
        obtain ⟨i,hi⟩ := hz
        exact ⟨i,Subtype.ext hi⟩⟩
  have he (i : ι) : (eqv i).val = f i := rfl
  unfold atomicEntropy
  rw [← eqv.tsum_eq]
  simp_rw [he,mix_singleton f w p hf, ENNReal.toReal_ofReal (hw _).le,
    mix_atomMass f w p hf hw hs]
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg]
  intro i _
  apply entropyTerm_nonneg p (w i) hp (hw i).le
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)

theorem mix_fourier (f : ι → UnitCircle) (w : ι → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i) (_hp : p ≤ 1) (n : ℕ) (hn : 0 < n) :
    circleFourier (finiteMix f w p) n = ∑ i, (w i:ℂ) * (f i).val^n := by
  let F : UnitCircle → ℂ := fun z => z.val^n
  have hi (i : ι) : Integrable F (ENNReal.ofReal (w i) • Measure.dirac (f i)) :=
    (integrable_dirac (by finiteness : ‖F (f i)‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  have hr : Integrable F (ENNReal.ofReal (1-p) • haar) :=
    (circle_character_integrable haar n).smul_measure ENNReal.ofReal_ne_top
  unfold circleFourier finiteMix
  change (∫ z, F z ∂((∑ i, ENNReal.ofReal (w i) • Measure.dirac (f i)) +
    ENNReal.ofReal (1-p) • haar)) = _
  rw [integral_add_measure (integrable_finsetSum_measure.2 (fun i _ => hi i)) hr,
    integral_finsetSum_measure (fun i _ => hi i), integral_smul_measure]
  change (∑ i, ∫ z, F z ∂(ENNReal.ofReal (w i) • Measure.dirac (f i))) +
    (ENNReal.ofReal (1-p)).toReal • circleFourier haar n = _
  rw [haar_fourier_zero n hn,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i),integral_dirac]
  exact Complex.real_smul

end FiniteMix

#print axioms mix_apply
#print axioms mix_probability
#print axioms mix_singleton
#print axioms mix_singleton_outside
#print axioms mix_atoms
#print axioms mix_atomMass
#print axioms mix_entropy
#print axioms mix_fourier


def headTailPoint {M : ℕ} (s : Fin M → UnitCircle) : Option (Fin M) → UnitCircle
  | none => circleBase
  | some i => s i

def headTailWeight {M : ℕ} (p b : ℝ) : Option (Fin M) → ℝ
  | none => p*b
  | some _ => p*(1-b)/(M:ℝ)

theorem headTail_injective {M : ℕ} (s : Fin M → UnitCircle)
    (hs : Injective s) (hn : ∀ i, s i ≠ circleBase) : Injective (headTailPoint s) := by
  intro i j h
  cases i <;> cases j <;> simp [headTailPoint] at h ⊢
  · exact (hn _ h.symm).elim
  · exact (hn _ h).elim
  · exact hs h

theorem headTail_mass (M : ℕ) (hM : 0 < M) (p b : ℝ) :
    ∑ i : Option (Fin M), headTailWeight p b i = p := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Fintype.sum_option]
  simp [headTailWeight]
  field_simp
  ring

theorem headTail_positive (M : ℕ) (hM : 0 < M) (p b : ℝ) (hp : 0 < p)
    (hb : 0 < b) (hb1 : b < 1) (i : Option (Fin M)) :
    0 < headTailWeight p b i := by
  cases i <;> simp only [headTailWeight] <;> positivity

theorem headTail_entropy (M : ℕ) (hM : 0 < M) (p b : ℝ) (hp : 0 < p)
    (hb : 0 < b) (hb1 : b < 1) :
    (∑ i : Option (Fin M), entropyTerm p (headTailWeight p b i)) =
      -b*Real.log b -(1-b)*Real.log (1-b)+(1-b)*Real.log M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hnorm : p*b/p = b := by field_simp
  have hnorm' : p*(1-b)/(M:ℝ)/p = (1-b)/(M:ℝ) := by field_simp
  rw [Fintype.sum_option]
  simp only [headTailWeight,entropyTerm,hnorm,hnorm',Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [Real.log_div (by linarith : 1-b ≠ 0) hm.ne']
  field_simp
  ring

theorem headTail_fourier (M : ℕ) (hM : 0 < M) (s : Fin M → UnitCircle)
    (p b x : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hb : 0 < b) (hb1 : b < 1)
    (hx : 0 < x) (n : ℕ) (hn : 0 < n)
    (hS : ‖∑ i, (s i).val^n‖ ≤ (M:ℝ)/x) :
    ‖circleFourier (finiteMix (headTailPoint s) (headTailWeight p b) p) n‖
      ≤ p*(b+(1-b)/x) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [mix_fourier _ _ _ (fun i => (headTail_positive M hM p b hp hb hb1 i).le) hp1 n hn,
    Fintype.sum_option]
  simp only [headTailWeight,headTailPoint,circleBase,one_pow,mul_one, ← Finset.mul_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ p*(1-b)/(M:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ p*b)]
  calc
    _ ≤ p*b + p*(1-b)/(M:ℝ)*((M:ℝ)/x) := by gcongr
    _ = _ := by field_simp

theorem tailSize_log (T : ℕ) (hT : 8 ≤ T) (x : ℝ)
    (hx : x = Real.log (Real.log (T:ℝ))) (hx1 : 1 ≤ x) :
    Real.log (tailSize T x) ≤ x + 2*Real.log x + Real.log 9 := by
  have ht8 : 8 ≤ (T:ℝ) := by exact_mod_cast hT
  have ht : 0 < (T:ℝ) := by linarith
  have hlog8 : Real.log 8 ≤ Real.log (T:ℝ) := Real.log_le_log (by norm_num) ht8
  have hlogT : 1 ≤ Real.log (T:ℝ) := by
    have he : 1 < Real.exp x := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [hx, Real.exp_log (Real.log_pos (by linarith))] at he
    exact he.le
  have hM : 0 < tailSize T x := tailSize_pos T (by omega) x (by linarith)
  have hc : (tailSize T x:ℝ) < 4*x^2*Real.log (8*(T:ℝ))+1 := by
    apply Nat.ceil_lt_add_one
    have : 1 < 8*(T:ℝ) := by linarith
    exact mul_nonneg (by positivity) (Real.log_pos this).le
  rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) ht.ne'] at hc
  have hmul : 4*x^2*(Real.log 8 + Real.log (T:ℝ)) ≤
      8*x^2*Real.log (T:ℝ) := by
    calc
      _ ≤ 4*x^2*(2*Real.log (T:ℝ)) := by gcongr; linarith
      _ = _ := by ring
  have h1 : 1 ≤ x^2*Real.log (T:ℝ) := by
    have : 1 ≤ x^2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le this hlogT
  have hMle : (tailSize T x:ℝ) ≤ 9*x^2*Real.log (T:ℝ) := by
    linarith
  have h := Real.log_le_log (by exact_mod_cast hM) hMle
  rw [Real.log_mul (by positivity : (9:ℝ)*x^2 ≠ 0) (by linarith : Real.log (T:ℝ) ≠ 0),
    Real.log_mul (by norm_num : (9:ℝ) ≠ 0) (by positivity : x^2 ≠ 0),
    Real.log_pow,← hx] at h
  norm_num at h
  linarith

theorem headTail_entropy_bound (T : ℕ) (hT : 8 ≤ T) (x c b : ℝ)
    (hx : x = Real.log (Real.log (T:ℝ))) (hx1 : 1 ≤ x)
    (hb : 0 < b) (hb1 : b < 1) (hc : 1-b = c+1/x) :
    -b*Real.log b -(1-b)*Real.log (1-b)+(1-b)*Real.log (tailSize T x)
      ≤ c*(x+2*Real.log x) + (4+Real.log 9) := by
  have hlog := tailSize_log T hT x hx hx1
  have hbin1 := Real.self_sub_one_le_mul_log hb.le
  have hbin2 := Real.self_sub_one_le_mul_log (by linarith : 0 ≤ 1-b)
  have hlogx := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
  have hdiv : (1/x)*(x+2*Real.log x) ≤ 3 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ (by linarith : 0 < x)).2 (by linarith)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hterm := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1-b)
  have hlast : (1-b)*Real.log 9 ≤ Real.log 9 := by nlinarith
  have hsplit : (1-b)*(x+2*Real.log x+Real.log 9) =
      c*(x+2*Real.log x)+(1/x)*(x+2*Real.log x)+(1-b)*Real.log 9 := by
    calc
      _ = (1-b)*(x+2*Real.log x)+(1-b)*Real.log 9 := by ring
      _ = _ := by rw [hc]; ring
  rw [hsplit] at hterm
  linarith

def upperError : ℝ := 4+Real.log 9

theorem finite_upper_witness (T : ℕ) (hT : 8 ≤ T) (a p : ℝ)
    (ha : 0 < a) (hap : a < p) (hp1 : p ≤ 1)
    (hx1 : 1 ≤ SpectralEntropy.Horizon.horizonX T) (hx2 : p/a < SpectralEntropy.Horizon.horizonX T) :
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
      (atomSet μ).Finite ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧
      atomicEntropy μ ≤ ENNReal.ofReal
        (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+2*Real.log (SpectralEntropy.Horizon.horizonX T))+upperError) := by
  let x := SpectralEntropy.Horizon.horizonX T
  let M := tailSize T x
  let b := a/p-1/x
  have hx : 0 < x := by dsimp [x]; linarith
  have hp : 0 < p := by linarith
  have hM : 0 < M := tailSize_pos T (by omega) x hx
  have hb : 0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ hx hp).mpr
    have h := (div_lt_iff₀ ha).mp hx2
    linarith
  have hb1 : b < 1 := by
    have h := (div_lt_one hp).mpr hap
    have h' : 0 < 1/x := by positivity
    dsimp [b]; linarith
  obtain ⟨s,hs,hn,hF⟩ := random_tail_exists T (by omega) x hx
  let f := headTailPoint s
  let w : Option (Fin M) → ℝ := headTailWeight p b
  have hf : Injective f := headTail_injective s hs hn
  have hw : ∀ i, 0 < w i := headTail_positive M hM p b hp hb hb1
  have hmass : ∑ i,w i = p := headTail_mass M hM p b
  refine ⟨finiteMix f w p,mix_probability f w p (fun i => (hw i).le) hmass hp1,
    mix_atomMass f w p hf hw hmass,?_,?_,?_⟩
  · rw [mix_atoms f w p hf hw]
    exact Set.finite_range _
  · intro n hn1 hnT
    have h := headTail_fourier M hM s p b x hp hp1 hb hb1 hx n (by omega) (hF n hn1 hnT)
    apply h.trans
    have hα : (1-b)/x ≤ 1/x := by gcongr; linarith
    calc
      _ ≤ p*(b+1/x) := by gcongr
      _ = a := by dsimp [b]; field_simp; ring
  · rw [mix_entropy f w p hp hf hw hmass]
    apply ENNReal.ofReal_le_ofReal
    change (∑ i : Option (Fin M), entropyTerm p (headTailWeight p b i)) ≤ _
    rw [headTail_entropy M hM p b hp hb hb1]
    apply headTail_entropy_bound T hT x ((p-a)/p) b rfl hx1 hb hb1
    dsimp [b]
    field_simp
    ring

theorem uniform_upper_witness (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
      (atomSet μ).Finite ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧
      atomicEntropy μ ≤ ENNReal.ofReal
        (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+2*Real.log (SpectralEntropy.Horizon.horizonX T))+upperError) := by
  have ht : Tendsto SpectralEntropy.Horizon.horizonX atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (max 1 (p/a+1)))
  refine ⟨max T₁ 8,?_⟩
  intro T hT
  have h := hT₁ T ((le_max_left _ _).trans hT)
  exact finite_upper_witness T ((le_max_right _ _).trans hT) a p ha hap hp
    ((le_max_left _ _).trans h) (by linarith [(le_max_right (1:ℝ) (p/a+1)).trans h])

theorem uniform_infimum_upper (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    let u := ENNReal.ofReal
        (((p-a)/p)*(SpectralEntropy.Horizon.horizonX T+2*Real.log (SpectralEntropy.Horizon.horizonX T))+upperError)
    entropyInfimum T a p ≤ u ∧ sInf (finiteAdmissibleEntropies T a p) ≤ u := by
  obtain ⟨T₀,hT₀⟩ := uniform_upper_witness a p ha hap hp
  refine ⟨T₀,?_⟩
  intro T hT
  obtain ⟨μ,hμ,hm,hfin,hF,he⟩ := hT₀ T hT
  exact ⟨(sInf_le (show atomicEntropy μ ∈ admissibleEntropies T a p from
      ⟨μ,hμ,hm,hF,rfl⟩)).trans he,
    (sInf_le (show atomicEntropy μ ∈ finiteAdmissibleEntropies T a p from
      ⟨μ,hμ,hm,hfin,hF,rfl⟩)).trans he⟩

/-- The zero-entropy branch has a single atom of mass p and Haar remainder. -/
theorem zero_entropy_witness (T : ℕ) (a p : ℝ) (hp : 0 < p) (hpa : p ≤ a) (hp1 : p ≤ 1) :
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
      (atomSet μ).Finite ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧ atomicEntropy μ = 0 := by
  let f : Unit → UnitCircle := fun _ => circleBase
  let w : Unit → ℝ := fun _ => p
  have hf : Injective f := fun _ _ _ => Subsingleton.elim _ _
  have hw : ∀ i, 0 < w i := fun _ => hp
  have hs : ∑ i,w i = p := by simp [w]
  refine ⟨finiteMix f w p,mix_probability f w p (fun _ => hp.le) hs hp1,
    mix_atomMass f w p hf hw hs,?_,?_,?_⟩
  · rw [mix_atoms f w p hf hw]; exact Set.finite_range _
  · intro n hn _
    rw [mix_fourier f w p (fun _ => hp.le) hp1 n (by omega)]
    simpa [f,w,circleBase,abs_of_pos hp] using hpa
  · rw [mix_entropy f w p hp hf hw hs]
    simp [w,entropyTerm,hp.ne']

theorem zero_entropy_infima (T : ℕ) (a p : ℝ) (hp : 0 < p) (hpa : p ≤ a) (hp1 : p ≤ 1) :
    entropyInfimum T a p = 0 ∧ sInf (finiteAdmissibleEntropies T a p) = 0 := by
  obtain ⟨μ,hμ,hm,hfin,hF,he⟩ := zero_entropy_witness T a p hp hpa hp1
  constructor <;> apply le_antisymm _ bot_le
  · exact (sInf_le (show atomicEntropy μ ∈ admissibleEntropies T a p from
      ⟨μ,hμ,hm,hF,rfl⟩)).trans_eq he
  · exact (sInf_le (show atomicEntropy μ ∈ finiteAdmissibleEntropies T a p from
      ⟨μ,hμ,hm,hfin,hF,rfl⟩)).trans_eq he

#print axioms headTail_injective
#print axioms headTail_mass
#print axioms headTail_positive
#print axioms headTail_entropy
#print axioms headTail_fourier
#print axioms tailSize_log
#print axioms headTail_entropy_bound
#print axioms finite_upper_witness
#print axioms uniform_upper_witness
#print axioms uniform_infimum_upper
#print axioms zero_entropy_witness
#print axioms zero_entropy_infima


/-- Both Eq. (2) bounds simultaneously, including finite-support infima and finiteness. -/
theorem circle_sharp_second_order (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let x := SpectralEntropy.Horizon.horizonX T
      let c := (p-a)/p
      let l := ENNReal.ofReal (c*(x+2*Real.log x-Real.log (Real.log x))-
        SpectralEntropy.Horizon.lowerError a p/p)
      let u := ENNReal.ofReal (c*(x+2*Real.log x)+upperError)
      l ≤ entropyInfimum T a p ∧ entropyInfimum T a p ≤ u ∧
      l ≤ sInf (finiteAdmissibleEntropies T a p) ∧
      sInf (finiteAdmissibleEntropies T a p) ≤ u ∧
      entropyInfimum T a p ≠ ⊤ ∧ sInf (finiteAdmissibleEntropies T a p) ≠ ⊤ := by
  obtain ⟨T₁,h₁⟩ := circle_infimum_lower a p ha hap hp
  obtain ⟨T₂,h₂⟩ := finite_circle_infimum_lower a p ha hap hp
  obtain ⟨T₃,h₃⟩ := uniform_infimum_upper a p ha hap hp
  refine ⟨max (max T₁ T₂) T₃,?_⟩
  intro T hT
  have hL := h₁ T (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
  have hLF := h₂ T (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
  obtain ⟨hu,huf⟩ := h₃ T (le_trans (le_max_right _ _) hT)
  unfold SpectralEntropy.Composition.D at hL hLF
  dsimp
  constructor
  · convert hL using 2; ring
  · refine ⟨hu,?_,huf,?_,?_⟩
    · convert hLF using 2; ring
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top huf

#print axioms circle_sharp_second_order


/-- The admissible families are nonempty, with a finite-atomic, finite-entropy
witness, for every finite horizon with a positive tolerance. -/
theorem finite_witness_every_horizon (T : ℕ) (a p : ℝ) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
      (atomSet μ).Finite ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖circleFourier μ n‖ ≤ a) ∧
      atomicEntropy μ ≠ ⊤ := by
  by_cases hpa : p ≤ a
  · obtain ⟨μ,hμ,hm,hfin,hF,he⟩ := zero_entropy_witness T a p hp hpa hp1
    exact ⟨μ,hμ,hm,hfin,hF,by simp [he]⟩
  · obtain ⟨T₀,hT₀⟩ := uniform_upper_witness a p ha (lt_of_not_ge hpa) hp1
    obtain ⟨μ,hμ,hm,hfin,hF,he⟩ := hT₀ (max T T₀) (le_max_right _ _)
    exact ⟨μ,hμ,hm,hfin,fun n h1 h2 => hF n h1 (h2.trans (le_max_left _ _)),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top he⟩

open scoped Asymptotics Topology

def binaryX (T : ℕ) : ℝ := Real.log (Real.log (T:ℝ)/Real.log 2)/Real.log 2

theorem horizonX_tendsto : Tendsto SpectralEntropy.Horizon.horizonX atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem binaryX_identity :
    ∀ᶠ T : ℕ in atTop, binaryX T =
      (SpectralEntropy.Horizon.horizonX T-Real.log (Real.log 2))/Real.log 2 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
  have hT' : 1 < (T:ℝ) := by exact_mod_cast (by omega : 1 < T)
  unfold binaryX SpectralEntropy.Horizon.horizonX
  rw [Real.log_div (Real.log_pos hT').ne' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem binaryX_tendsto : Tendsto binaryX atTop atTop := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [binaryX_identity,
    horizonX_tendsto.eventually_ge_atTop (b*Real.log 2+Real.log (Real.log 2))] with T h h'
  rw [h,le_div_iff₀ hL]
  linarith

theorem binary_log_difference :
    Tendsto (fun T => Real.log (binaryX T)-Real.log (SpectralEntropy.Horizon.horizonX T))
      atTop (𝓝 (-Real.log (Real.log 2))) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (Real.tendsto_log_comp_add_sub_log (-Real.log (Real.log 2))).comp horizonX_tendsto
  have h' : Tendsto (fun T : ℕ => (Real.log (SpectralEntropy.Horizon.horizonX T + -Real.log (Real.log 2)) -
      Real.log (SpectralEntropy.Horizon.horizonX T))-Real.log (Real.log 2)) atTop
      (𝓝 (0-Real.log (Real.log 2))) := h.sub tendsto_const_nhds
  rw [zero_sub] at h'
  apply h'.congr'
  filter_upwards [binaryX_identity,
    horizonX_tendsto.eventually_gt_atTop (Real.log (Real.log 2))] with T hT hx
  rw [hT, Real.log_div (sub_pos.mpr hx).ne' hL.ne']
  ring_nf

theorem nats_normalized_error (F : ℕ → ℝ≥0∞) (c C₁ C₂ : ℝ) (hc : 0 < c)
    (h : ∀ᶠ T : ℕ in atTop,
      let x := SpectralEntropy.Horizon.horizonX T
      ENNReal.ofReal (c*(x+2*Real.log x-Real.log (Real.log x))-C₁) ≤ F T ∧
      F T ≤ ENNReal.ofReal (c*(x+2*Real.log x)+C₂) ∧ F T ≠ ⊤) :
    Tendsto (fun T => ((F T).toReal-c*(SpectralEntropy.Horizon.horizonX T+
      2*Real.log (SpectralEntropy.Horizon.horizonX T)))/Real.log (SpectralEntropy.Horizon.horizonX T)) atTop (𝓝 0) := by
  let x := SpectralEntropy.Horizon.horizonX
  have hl : Tendsto (fun T : ℕ => Real.log (x T)) atTop atTop :=
    Real.tendsto_log_atTop.comp horizonX_tendsto
  have hll := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hc1 : Tendsto (fun T : ℕ => C₁/Real.log (x T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hc2 : Tendsto (fun T : ℕ => C₂/Real.log (x T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hlow : Tendsto (fun T : ℕ => (-c*Real.log (Real.log (x T))-C₁)/Real.log (x T))
      atTop (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := -c)).mul hll
    have h'' := h'.sub hc1
    simp only [mul_zero,sub_zero] at h''
    apply h''.congr'
    exact Eventually.of_forall fun T => by dsimp [Function.comp_def]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hc2
  · filter_upwards [h,hl.eventually_gt_atTop 0] with T hT ht
    obtain ⟨hL,_,hfin⟩ := hT
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hL
    apply div_le_div_of_nonneg_right _ ht.le
    dsimp [x] at *
    linarith
  · filter_upwards [h,hl.eventually_gt_atTop 0,horizonX_tendsto.eventually_gt_atTop (|C₂|/c+1)]
      with T hT ht hx
    obtain ⟨_,hU,_⟩ := hT
    have hpos : 0 ≤ c*(SpectralEntropy.Horizon.horizonX T+2*Real.log (SpectralEntropy.Horizon.horizonX T))+C₂ := by
      have h1 := (div_lt_iff₀ hc).mp (by linarith : |C₂|/c < SpectralEntropy.Horizon.horizonX T)
      dsimp [x] at ht
      nlinarith [neg_abs_le C₂]
    have hreal := ENNReal.toReal_le_of_le_ofReal hpos hU
    apply div_le_div_of_nonneg_right _ ht.le
    dsimp [x] at *
    linarith

/-- Change from nats to bits and prove the actual little-o expression in Eq. (3). -/
theorem bits_from_nats (F : ℕ → ℝ≥0∞) (c : ℝ)
    (h : Tendsto (fun T => ((F T).toReal-c*(SpectralEntropy.Horizon.horizonX T+
      2*Real.log (SpectralEntropy.Horizon.horizonX T)))/Real.log (SpectralEntropy.Horizon.horizonX T)) atTop (𝓝 0)) :
    (fun T => (F T).toReal/Real.log 2 - c*binaryX T -
      2*c*(Real.log (binaryX T)/Real.log 2))
        =o[atTop] (fun T => Real.log (binaryX T)/Real.log 2) := by
  let x := SpectralEntropy.Horizon.horizonX
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Tendsto (fun T : ℕ => Real.log (binaryX T)) atTop atTop :=
    Real.tendsto_log_atTop.comp binaryX_tendsto
  have hd := binary_log_difference.div_atTop hlogX
  have hratio : Tendsto (fun T : ℕ => Real.log (x T)/Real.log (binaryX T)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hd
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [hlogX.eventually_ne_atTop 0] with T hT
    dsimp [x]
    field_simp
    ring
  have hterm := h.mul hratio
  have hconst : Tendsto (fun T : ℕ => c*Real.log (Real.log 2)/Real.log (binaryX T))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlogX
  have hdiff := (tendsto_const_nhds (x := -2*c)).mul hd
  have hsum := (hterm.add hconst).add hdiff
  simp only [zero_mul,zero_add,mul_zero] at hsum
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [hlogX.eventually_ne_atTop 0] with T hT
    simp [hT,hL.ne']
  · apply hsum.congr'
    filter_upwards [binaryX_identity,hlogX.eventually_ne_atTop 0,
      (Real.tendsto_log_atTop.comp horizonX_tendsto).eventually_ne_atTop 0] with T hb hbx hx
    dsimp [x] at *
    rw [hb] at *
    field_simp
    ring

theorem circle_second_order_bits (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    let c := (p-a)/p
    ((fun T => (entropyInfimum T a p).toReal/Real.log 2 - c*binaryX T -
      2*c*(Real.log (binaryX T)/Real.log 2))
        =o[atTop] (fun T => Real.log (binaryX T)/Real.log 2)) ∧
    ((fun T => (sInf (finiteAdmissibleEntropies T a p)).toReal/Real.log 2 - c*binaryX T -
      2*c*(Real.log (binaryX T)/Real.log 2))
        =o[atTop] (fun T => Real.log (binaryX T)/Real.log 2)) := by
  let c := (p-a)/p
  have hc : 0 < c := div_pos (sub_pos.mpr hap) (ha.trans hap)
  obtain ⟨T₀,hT₀⟩ := circle_sharp_second_order a p ha hap hp
  constructor <;> apply bits_from_nats <;> apply nats_normalized_error _ c (SpectralEntropy.Horizon.lowerError a p/p) upperError hc
  · filter_upwards [eventually_ge_atTop T₀] with T hT
    obtain ⟨hl,hu,_,_,hfin,_⟩ := hT₀ T hT
    exact ⟨hl,hu,hfin⟩
  · filter_upwards [eventually_ge_atTop T₀] with T hT
    obtain ⟨_,_,hl,hu,_,hfin⟩ := hT₀ T hT
    exact ⟨hl,hu,hfin⟩

#print axioms finite_witness_every_horizon
#print axioms horizonX_tendsto
#print axioms binaryX_identity
#print axioms binaryX_tendsto
#print axioms binary_log_difference
#print axioms nats_normalized_error
#print axioms bits_from_nats
#print axioms circle_second_order_bits

end
end SpectralEntropy.Upper
