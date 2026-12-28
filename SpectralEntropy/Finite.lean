module

public import SpectralEntropy.Upper

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

open scoped BigOperators ENNReal Topology
open Set Finset MeasureTheory Filter Function
open SpectralEntropy.Measure
namespace SpectralEntropy.Finite
noncomputable section

def alignL (η : ℝ) : ℕ := ⌈1/η⌉₊ + 1
def alignM (η : ℝ) : ℕ := ⌈2*Real.pi*(alignL η : ℝ)/Real.sqrt (2*η)⌉₊

theorem align_scales (η : ℝ) (hη : 0 < η) :
    2 ≤ alignL η ∧ 0 < alignM η ∧
    1/η ≤ (alignL η : ℝ)-1 ∧ (2*Real.pi/(alignM η : ℝ))^2 ≤ 2*η := by
  have hceil : 1/η ≤ (⌈1/η⌉₊ : ℝ) := Nat.le_ceil _
  have hL : 1 ≤ ⌈1/η⌉₊ := by
    have hp : 0 < (1:ℝ)/η := by positivity
    by_contra! h
    have hz : ⌈1/η⌉₊ = 0 := by omega
    rw [hz, Nat.cast_zero] at hceil
    linarith
  have hL2 : 2 ≤ alignL η := by unfold alignL; omega
  have hLr : (1:ℝ) ≤ alignL η := by exact_mod_cast (show 1 ≤ alignL η by omega)
  have hroot : 0 < Real.sqrt (2*η) := Real.sqrt_pos.2 (by positivity)
  have hM : 2*Real.pi*(alignL η : ℝ)/Real.sqrt (2*η) ≤ (alignM η : ℝ) := Nat.le_ceil _
  have hMr : 0 < (alignM η : ℝ) := lt_of_lt_of_le (by positivity) hM
  refine ⟨hL2,by exact_mod_cast hMr,?_,?_⟩
  · unfold alignL
    push_cast
    linarith
  · have h := (div_le_iff₀ hroot).mp hM
    have h' : 2*Real.pi ≤ (alignM η : ℝ)*Real.sqrt (2*η) := by
      nlinarith [mul_le_mul_of_nonneg_left hLr (show 0 ≤ 2*Real.pi by positivity)]
    have h'' : 2*Real.pi/(alignM η:ℝ) ≤ Real.sqrt (2*η) :=
      (div_le_iff₀ hMr).2 (h'.trans_eq (mul_comm _ _))
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.pi/(alignM η:ℝ)) h'' 2
    rw [Real.sq_sqrt (show 0 ≤ 2*η by positivity)] at hs
    exact hs

/-- Strict-capacity pigeonhole: L samples in a common box already at
T = (L−1)m^k. No arithmetic-progression assumption is needed. -/
theorem align_cluster {ι : Type*} [Fintype ι] {T k L m : ℕ}
    (hL : 1 ≤ L) (hm : 0 < m) (hk : Fintype.card ι ≤ k)
    (hcap : (L-1)*m^k ≤ T) (θ : ι → ℝ) :
    ∃ n : Fin L → Fin (T+1), Injective n ∧
      ∀ i j l, SpectralEntropy.Phase.cell m hm ((n i).val * θ l) =
        SpectralEntropy.Phase.cell m hm ((n j).val * θ l) := by
  classical
  let f : Fin (T+1) → (ι → Fin m) := fun i l => SpectralEntropy.Phase.cell m hm (i.val*θ l)
  have hpow : m^(Fintype.card ι) ≤ m^k :=
    Nat.pow_le_pow_right (by omega) hk
  have hstrict : Fintype.card (ι → Fin m)*(L-1) < Fintype.card (Fin (T+1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h := Nat.mul_le_mul_left (L-1) hpow
    rw [Nat.mul_comm (m^Fintype.card ι)]
    omega
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := L-1) hstrict
  have hcard : L ≤ (Finset.univ.filter fun i => f i = c).card := by omega
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq hcard
  let e : s ≃ Fin L := Fintype.equivFinOfCardEq (by simpa using hcard)
  have hcell (i : Fin L) : f (e.symm i).val = c :=
    (Finset.mem_filter.mp (hs (e.symm i).property)).2
  exact ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,
    fun i j l => congrFun ((hcell i).trans (hcell j).symm) l⟩

theorem aligned_cos {m : ℕ} (hm : 0 < m) (η t u : ℝ)
    (hscale : (2*Real.pi/(m:ℝ))^2 ≤ 2*η)
    (hcell : SpectralEntropy.Phase.cell m hm t = SpectralEntropy.Phase.cell m hm u) :
    1-η ≤ Real.cos (t-u) := by
  rw [SpectralEntropy.Phase.centered_cos_sub m hm t u hcell]
  have ht := SpectralEntropy.Phase.centered_bound m hm t
  have hu := SpectralEntropy.Phase.centered_bound m hm u
  have h : |SpectralEntropy.Phase.centered m hm t - SpectralEntropy.Phase.centered m hm u| ≤
      Real.pi/m + Real.pi/m := by
    calc
      _ ≤ |SpectralEntropy.Phase.centered m hm t| + |SpectralEntropy.Phase.centered m hm u| := by
        rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (SpectralEntropy.Phase.centered m hm t) (-SpectralEntropy.Phase.centered m hm u)
      _ ≤ _ := add_le_add ht hu
  have h' : |SpectralEntropy.Phase.centered m hm t - SpectralEntropy.Phase.centered m hm u| ≤
      2*Real.pi/(m:ℝ) := by
    rw [show 2*Real.pi/(m:ℝ) = Real.pi/m + Real.pi/m by ring]
    exact h
  have hs := (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans hscale
  rw [sq_abs] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := SpectralEntropy.Phase.centered m hm t - SpectralEntropy.Phase.centered m hm u)]

theorem circle_cos_moment (μ : Measure UnitCircle) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ z, Real.cos ((n:ℝ)*circlePhase z) ∂μ) = (circleFourier μ n).re := by
  have h := integral_re (circle_character_integrable μ n)
  change (∫ z : UnitCircle, (z.val^n).re ∂μ) = (circleFourier μ n).re at h
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => (circle_character_real z n).symm

def alignKernel {L : ℕ} (n : Fin L → ℕ) (z : UnitCircle) : ℝ :=
  ∑ i, ∑ j, Real.cos ((n i : ℝ)*circlePhase z - (n j : ℝ)*circlePhase z)

theorem alignKernel_nonneg {L : ℕ} (n : Fin L → ℕ) (z : UnitCircle) :
    0 ≤ alignKernel n z := by
  have h : alignKernel n z =
      (∑ i, Real.cos ((n i : ℝ)*circlePhase z))^2 +
      (∑ i, Real.sin ((n i : ℝ)*circlePhase z))^2 := by
    simp only [alignKernel,Real.cos_sub,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [h]
  positivity

theorem alignKernel_lower {L : ℕ} (n : Fin L → ℕ) (η : ℝ) (z : UnitCircle)
    (hcos : ∀ i j, i ≠ j → 1-η ≤
      Real.cos ((n i : ℝ)*circlePhase z - (n j : ℝ)*circlePhase z)) :
    (L:ℝ)^2-(L:ℝ)*((L:ℝ)-1)*η ≤ alignKernel n z := by
  classical
  let F : Matrix (Fin L) (Fin L) ℝ := fun i j =>
    2-Real.cos ((n i:ℝ)*circlePhase z - (n j:ℝ)*circlePhase z)
  have hd : ∀ i, F i i = 1 := by intro i; norm_num [F]
  have ho : ∀ i j, i ≠ j → F i j ≤ 1+η := by
    intro i j hij
    have h := hcos i j hij
    dsimp [F]; linarith
  have h := SpectralEntropy.Phase.gram_mean_upper F (1+η) hd ho
  simp only [F,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold alignKernel
  linarith

theorem alignKernel_integrable (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (n : Fin L → ℕ) : Integrable (alignKernel n) μ := by
  unfold alignKernel
  apply integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  apply (integrable_const (1:ℝ) (μ := μ)).mono
    (Real.continuous_cos.measurable.comp
      ((measurable_const.mul circlePhase_measurable).sub
        (measurable_const.mul circlePhase_measurable))).aestronglyMeasurable
  exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using (Real.abs_cos_le_one ((n i:ℝ)*circlePhase z-(n j:ℝ)*circlePhase z))

theorem alignKernel_integral_upper_pair (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (n : Fin L → ℕ) (hn : Injective n)
    (a : ℝ) (hF : ∀ i j, n j < n i → ‖circleFourier μ (n i-n j)‖ ≤ a) :
    (∫ z, alignKernel n z ∂μ) ≤ (L:ℝ)^2*a+L*(1-a) := by
  let F : Matrix (Fin L) (Fin L) ℝ := SpectralEntropy.Phase.measureGram μ
    (fun i z => (n i:ℝ)*circlePhase z)
  have hi (i j : Fin L) : Integrable
      (fun z : UnitCircle => Real.cos ((n i:ℝ)*circlePhase z-(n j:ℝ)*circlePhase z)) μ := by
    apply (integrable_const (1:ℝ) (μ := μ)).mono
      (Real.continuous_cos.measurable.comp
        ((measurable_const.mul circlePhase_measurable).sub
          (measurable_const.mul circlePhase_measurable))).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using (Real.abs_cos_le_one ((n i:ℝ)*circlePhase z-(n j:ℝ)*circlePhase z))
  have hdiag : ∀ i, F i i = 1 := by intro i; simp [F,SpectralEntropy.Phase.measureGram]
  have hswap (i j : Fin L) : F i j = F j i := by
    unfold F SpectralEntropy.Phase.measureGram
    congr 1
    funext z
    rw [← Real.cos_neg,neg_sub]
  have hordered (i j : Fin L) (hij : n j < n i) : F i j ≤ a := by
    have he : (fun z : UnitCircle => Real.cos ((n i:ℝ)*circlePhase z-(n j:ℝ)*circlePhase z)) =
        fun z => Real.cos (((n i-n j:ℕ):ℝ)*circlePhase z) := by
      funext z
      rw [Nat.cast_sub hij.le,sub_mul]
    change (∫ z, _ ∂μ) ≤ a
    rw [he,circle_cos_moment]
    exact (Complex.re_le_norm _).trans (hF i j hij)
  have hoff (i j : Fin L) (hij : i ≠ j) : F i j ≤ a := by
    rcases lt_or_gt_of_ne (fun h => hij (hn h)) with h|h
    · rw [hswap]; exact hordered j i h
    · exact hordered i j h
  have hsum : (∫ z, alignKernel n z ∂μ) = ∑ i, ∑ j, F i j := by
    simp only [alignKernel,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
      integral_finsetSum _ (fun j _ => hi _ j),F,SpectralEntropy.Phase.measureGram]
  rw [hsum]
  exact SpectralEntropy.Phase.gram_mean_upper F a hdiag hoff

theorem alignKernel_integral_upper (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    {L T : ℕ} (n : Fin L → ℕ) (hn : Injective n) (hT : ∀ i, n i ≤ T)
    (a : ℝ) (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a) :
    (∫ z, alignKernel n z ∂μ) ≤ (L:ℝ)^2*a+L*(1-a) := by
  apply alignKernel_integral_upper_pair μ n hn a
  intro i j hij
  apply hF _ (by omega)
  exact (Nat.sub_le _ _).trans (hT i)

/-- Manuscript Lemma 2, using common-box samples and the off-diagonal
pair average, which is a positive Gram average rather than a progression. -/
theorem lemma2 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (T k : ℕ) (a η : ℝ) (hη : 0 < η) (_hη1 : η < 1)
    (_hk : 1 ≤ k) (hcap : (alignL η-1)*alignM η^k ≤ T)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a)
    (s : Finset UnitCircle) (hs : s.card ≤ k) :
    (μ (s : Set UnitCircle)).toReal ≤ a+η := by
  classical
  let L := alignL η
  let m := alignM η
  obtain ⟨hL,hm,hrec,hscale⟩ := align_scales η hη
  obtain ⟨t,ht,hcell⟩ := align_cluster (ι := s) (L := L) (m := m)
    (by dsimp [L]; omega) hm (by simpa using hs) hcap (fun z => circlePhase z.val)
  let n : Fin L → ℕ := fun i => (t i).val
  have hn : Injective n := fun i j h => ht (Fin.ext h)
  have hnT (i : Fin L) : n i ≤ T := by have := (t i).isLt; dsimp [n]; omega
  let b := (μ (s : Set UnitCircle)).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hb1 : b ≤ 1 := by
    have hh : μ (s:Set UnitCircle) ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞) hh
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  let c : ℝ := (L:ℝ)^2-L*((L:ℝ)-1)*η
  have hpoint (z : UnitCircle) (hz : z ∈ s) : c ≤ alignKernel n z := by
    apply alignKernel_lower
    intro i j _
    exact aligned_cos hm η _ _ hscale (hcell i j ⟨z,hz⟩)
  have hmeas : MeasurableSet (s:Set UnitCircle) := s.finite_toSet.measurableSet
  have hlow : c*b ≤ ∫ z, alignKernel n z ∂μ := by
    have hi : Integrable ((s:Set UnitCircle).indicator (fun _ => c)) μ :=
      (integrable_const c).indicator hmeas
    have hp : ((s:Set UnitCircle).indicator (fun _ => c)) ≤ alignKernel n := by
      intro z
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]; exact hpoint z hz
      · rw [Set.indicator_of_notMem hz]; exact alignKernel_nonneg n z
    have h := integral_mono hi (alignKernel_integrable μ n) hp
    rw [integral_indicator_const c hmeas] at h
    simpa [Measure.real,b,smul_eq_mul,mul_comm] using h
  have hu := alignKernel_integral_upper μ n hn hnT a hF
  have hcomb : c*b ≤ (L:ℝ)^2*a+L*(1-a) := hlow.trans hu
  have hpos : 0 < (L:ℝ)*((L:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hr : (1-b) ≤ (1-b)*η*((L:ℝ)-1) := by
    have hx := (div_le_iff₀ hη).1 hrec
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb1)]
  have hstep : (b-a-η)*((L:ℝ)*((L:ℝ)-1)) ≤ 0 := by
    dsimp [c] at hcomb
    have hs := mul_le_mul_of_nonneg_left hr (show 0 ≤ (L:ℝ) by positivity)
    nlinarith
  have h : b-a-η ≤ 0 := nonpos_of_mul_nonpos_left hstep hpos
  linarith

theorem lemma2_stride (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (T k d : ℕ) (hd : 0 < d) (a η : ℝ) (hη : 0 < η) (_hη1 : η < 1)
    (_hk : 1 ≤ k) (hcap : (alignL η-1)*alignM η^k ≤ T)
    (hF : ∀ j : ℕ, d ≤ j → ‖circleFourier μ j‖ ≤ a)
    (s : Finset UnitCircle) (hs : s.card ≤ k) :
    (μ (s : Set UnitCircle)).toReal ≤ a+η := by
  classical
  let L := alignL η
  let m := alignM η
  obtain ⟨hL,hm,hrec,hscale⟩ := align_scales η hη
  obtain ⟨t,ht,hcell⟩ := align_cluster (ι := s) (L := L) (m := m)
    (by dsimp [L]; omega) hm (by simpa using hs) hcap (fun z => (d:ℝ)*circlePhase z.val)
  let n : Fin L → ℕ := fun i => d*(t i).val
  have hn : Injective n := by
    intro i j h
    apply ht
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hd h
  have hsep (i j : Fin L) (hij : n j < n i) : d ≤ n i-n j := by
    have htlt : (t j).val < (t i).val := Nat.lt_of_mul_lt_mul_left hij
    dsimp [n]
    rw [← Nat.mul_sub_left_distrib]
    simpa using Nat.mul_le_mul_left d (show 1 ≤ (t i).val-(t j).val by omega)
  let b := (μ (s : Set UnitCircle)).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hb1 : b ≤ 1 := by
    have hh : μ (s:Set UnitCircle) ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞) hh
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  let c : ℝ := (L:ℝ)^2-L*((L:ℝ)-1)*η
  have hpoint (z : UnitCircle) (hz : z ∈ s) : c ≤ alignKernel n z := by
    apply alignKernel_lower
    intro i j _
    have he (i : Fin L) : (n i:ℝ)*circlePhase z =
        ((t i).val:ℝ)*((d:ℝ)*circlePhase z) := by
      dsimp [n]
      push_cast
      ring
    rw [he i,he j]
    exact aligned_cos hm η _ _ hscale (hcell i j ⟨z,hz⟩)
  have hmeas : MeasurableSet (s:Set UnitCircle) := s.finite_toSet.measurableSet
  have hlow : c*b ≤ ∫ z, alignKernel n z ∂μ := by
    have hi : Integrable ((s:Set UnitCircle).indicator (fun _ => c)) μ :=
      (integrable_const c).indicator hmeas
    have hp : ((s:Set UnitCircle).indicator (fun _ => c)) ≤ alignKernel n := by
      intro z
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]; exact hpoint z hz
      · rw [Set.indicator_of_notMem hz]; exact alignKernel_nonneg n z
    have h := integral_mono hi (alignKernel_integrable μ n) hp
    rw [integral_indicator_const c hmeas] at h
    simpa [Measure.real,b,smul_eq_mul,mul_comm] using h
  have hu := alignKernel_integral_upper_pair μ n hn a (fun i j hij => hF _ (hsep i j hij))
  have hcomb : c*b ≤ (L:ℝ)^2*a+L*(1-a) := hlow.trans hu
  have hpos : 0 < (L:ℝ)*((L:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hr : (1-b) ≤ (1-b)*η*((L:ℝ)-1) := by
    have hx := (div_le_iff₀ hη).1 hrec
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb1)]
  have hstep : (b-a-η)*((L:ℝ)*((L:ℝ)-1)) ≤ 0 := by
    dsimp [c] at hcomb
    have hs := mul_le_mul_of_nonneg_left hr (show 0 ≤ (L:ℝ) by positivity)
    nlinarith
  have h : b-a-η ≤ 0 := nonpos_of_mul_nonpos_left hstep hpos
  linarith

#print axioms align_scales
#print axioms align_cluster
#print axioms aligned_cos
#print axioms circle_cos_moment
#print axioms alignKernel_nonneg
#print axioms alignKernel_lower
#print axioms alignKernel_integrable
#print axioms alignKernel_integral_upper_pair
#print axioms alignKernel_integral_upper
#print axioms lemma2
#print axioms lemma2_stride


theorem picked_card {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) : (picked μ k).card ≤ k := by
  classical
  induction k with
  | zero => simp [picked]
  | succ k ih =>
    rw [picked_step]
    cases h : pick μ k with
    | none => exact ih.trans (Nat.le_succ k)
    | some z => exact (Finset.card_insert_le _ _).trans (by omega)

theorem picked_mass {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    (μ (picked μ k : Set α)).toReal = ∑ j ∈ Finset.range k, weight μ j := by
  classical
  induction k with
  | zero => simp [picked]
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih,picked_step]
    cases h : pick μ k with
    | none => simp [weight,pickMass,h]
    | some z =>
      have hp := pick_spec μ k
      rw [h] at hp
      have hd : Disjoint ({z}:Set α) (picked μ k : Set α) :=
        Set.disjoint_singleton_left.2 hp.1
      rw [Finset.coe_insert,← Set.singleton_union,measure_union hd (picked μ k).finite_toSet.measurableSet,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      simp [weight,pickMass,h,add_comm]

def binaryLog (x : ℝ) : ℝ := Real.log x / Real.log 2

def atomicBits (μ : Measure UnitCircle) : ℝ≥0∞ :=
  atomicEntropy μ * ENNReal.ofReal (1/Real.log 2)

/-- Equation (4), including the infinite-entropy branch, first in nats. -/
theorem cor3_nats (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (hp : 0 < atomMass μ) (T k : ℕ) (a η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hk : 1 ≤ k)
    (hcap : (alignL η-1)*alignM η^k ≤ T)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a) :
    ENNReal.ofReal (max 0 (atomMass μ-a-η)*Real.log (k:ℝ)) ≤
      ENNReal.ofReal (atomMass μ)*atomicEntropy μ := by
  by_cases he : atomicEntropy μ = ∞
  · rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']
    exact le_top
  have hb := lemma2 μ T k a η hη hη1 hk hcap hF (picked μ k) (picked_card μ k)
  rw [picked_mass μ k] at hb
  obtain ⟨hs,heq⟩ := entropy_finite_bridge μ circleBase hp he
  have htail := SpectralEntropy.Phase.tail_entropy_bound (weight μ) (weight_nonneg μ)
    (weight_antitone μ) (atomMass μ) hp (weight_hasSum μ) hs k hk
  have hlog : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hm := mul_le_mul_of_nonneg_right (show atomMass μ-a-η ≤
      atomMass μ-∑ j ∈ Finset.range k, weight μ j by linarith) hlog
  apply (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)).2
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,heq]
  have hmul : atomMass μ * (SpectralEntropy.Composition.hweight (weight μ) (atomMass μ)/atomMass μ) =
      SpectralEntropy.Composition.hweight (weight μ) (atomMass μ) := by field_simp
  rw [hmul]
  have hbound : atomMass μ-a-η ≤ atomMass μ - ∑ j ∈ Finset.range k, weight μ j := by linarith
  by_cases h : 0 ≤ atomMass μ-a-η
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right hbound hlog).trans htail
  · rw [max_eq_left (le_of_not_ge h),zero_mul,← hmul,← heq]
    positivity

/-- Equation (4) in the manuscript's bits convention. The proof also covers k=1. -/
theorem cor3_eq4 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (hp : 0 < atomMass μ) (T k : ℕ) (a η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hk : 1 ≤ k)
    (hcap : (alignL η-1)*alignM η^k ≤ T)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a) :
    ENNReal.ofReal (max 0 (atomMass μ-a-η)*binaryLog (k:ℝ)) ≤
      ENNReal.ofReal (atomMass μ)*atomicBits μ := by
  have h := cor3_nats μ hp T k a η hη hη1 hk hcap hF
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : ENNReal.ofReal (max 0 (atomMass μ-a-η)*Real.log (k:ℝ))*ENNReal.ofReal (1/Real.log 2) ≤
      (ENNReal.ofReal (atomMass μ)*atomicEntropy μ)*ENNReal.ofReal (1/Real.log 2) := by gcongr
  unfold atomicBits binaryLog
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ max 0 (atomMass μ-a-η)*Real.log (k:ℝ))] at h'
  rw [← mul_assoc]
  convert h' using 2
  ring

/-- Equation (5), under a finite measured or certified entropy upper bound. -/
theorem cor3_eq5 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (hp : 0 < atomMass μ) (T k : ℕ) (a η s : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hk : 2 ≤ k)
    (hcap : (alignL η-1)*alignM η^k ≤ T)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a)
    (hs0 : 0 ≤ s) (hs : atomicBits μ ≤ ENNReal.ofReal s)
    (hsk : s < binaryLog (k:ℝ)) :
    atomMass μ ≤ min 1 ((a+η)/(1-s/binaryLog (k:ℝ))) := by
  have hlog : 0 < binaryLog (k:ℝ) := div_pos
    (Real.log_pos (by exact_mod_cast (show 1 < k by omega))) (Real.log_pos (by norm_num))
  have hb : ENNReal.ofReal (atomMass μ)*atomicBits μ ≤ ENNReal.ofReal (atomMass μ)*ENNReal.ofReal s := by gcongr
  have h := (cor3_eq4 μ hp T k a η hη hη1 (by omega) hcap hF).trans hb
  rw [← ENNReal.ofReal_mul hp.le] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.le hs0)).1 h
  have hraw : (atomMass μ-a-η)*binaryLog (k:ℝ) ≤ atomMass μ*s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog.le).trans h'
  have hden : 0 < 1-s/binaryLog (k:ℝ) := by
    have := (div_lt_one hlog).2 hsk
    linarith
  apply le_min (atomMass_le_one μ)
  apply (le_div_iff₀ hden).2
  have hh := (le_div_iff₀ hlog).2 hraw
  calc
    atomMass μ*(1-s/binaryLog (k:ℝ)) =
        atomMass μ - (atomMass μ*s)/binaryLog (k:ℝ) := by ring
    _ ≤ a+η := by linarith

/-- Equation (6), whose pure-atomic scope is explicit, and whose
floor-plus-one horizon is the exact manuscript integer. -/
theorem cor3_eq6 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (hp : atomMass μ = 1) (T : ℕ) (a η s : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hgap : η < 1-a)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ T → ‖circleFourier μ j‖ ≤ a)
    (hs0 : 0 ≤ s) (hs : atomicBits μ ≤ ENNReal.ofReal s) :
    T < (alignL η-1)*alignM η^(⌊(2:ℝ)^(s/(1-a-η))⌋₊+1) := by
  let v : ℝ := (2:ℝ)^(s/(1-a-η))
  let k : ℕ := ⌊v⌋₊+1
  have hgap' : 0 < 1-a-η := by linarith
  have hv : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hvk : v < (k:ℝ) := by
    unfold k
    push_cast
    exact Nat.lt_floor_add_one _
  have hlog : s/(1-a-η) < binaryLog (k:ℝ) := by
    have hh := Real.log_lt_log hv hvk
    rw [show v = (2:ℝ)^(s/(1-a-η)) from rfl,Real.log_rpow (by norm_num)] at hh
    exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2 hh
  change T < (alignL η-1)*alignM η^k
  by_contra! hcap
  have hh := cor3_eq4 μ (by rw [hp]; norm_num) T k a η hη hη1 hk hcap hF
  rw [hp,ENNReal.ofReal_one,one_mul,max_eq_right hgap'.le] at hh
  have h' := (ENNReal.ofReal_le_ofReal_iff hs0).1 (hh.trans hs)
  have hstrict := (div_lt_iff₀ hgap').1 hlog
  nlinarith

#print axioms picked_card
#print axioms picked_mass
#print axioms cor3_nats
#print axioms cor3_eq4
#print axioms cor3_eq5
#print axioms cor3_eq6


open SpectralEntropy.Upper

/-- Intrinsic entropy values for the subclass in Corollary 7:
a distinguished atom of mass b in (0,1), M other distinct points,
each of mass (1-b)/M, and no atomless part. -/
def distinguishedEntropies (T : ℕ) (a : ℝ) : Set ℝ≥0∞ :=
  {h | ∃ (M : ℕ) (b : ℝ) (f : Option (Fin M) → UnitCircle),
    0 < M ∧ 0 < b ∧ b < 1 ∧ Injective f ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ T →
      ‖circleFourier (finiteMix f (headTailWeight 1 b) 1) j‖ ≤ a) ∧
    h = atomicEntropy (finiteMix f (headTailWeight 1 b) 1)}

theorem distinguished_subset (T : ℕ) (a : ℝ) :
    distinguishedEntropies T a ⊆ admissibleEntropies T a 1 := by
  rintro h ⟨M,b,f,hM,hb,hb1,hf,hF,rfl⟩
  have hw := headTail_positive M hM 1 b (by norm_num) hb hb1
  have hmass := headTail_mass M hM 1 b
  exact ⟨finiteMix f (headTailWeight 1 b) 1,
    mix_probability f (headTailWeight 1 b) 1 (fun i => (hw i).le) hmass (by norm_num),
    mix_atomMass f (headTailWeight 1 b) 1 hf hw hmass,hF,rfl⟩

theorem distinguished_upper_witness (T : ℕ) (hT : 8 ≤ T) (a : ℝ)
    (ha : 0 < a) (ha1 : a < 1)
    (hx1 : 1 ≤ SpectralEntropy.Horizon.horizonX T) (hx2 : 1/a < SpectralEntropy.Horizon.horizonX T) :
    ∃ h ∈ distinguishedEntropies T a, h ≤ ENNReal.ofReal
      (((1-a)/1)*(SpectralEntropy.Horizon.horizonX T+2*Real.log (SpectralEntropy.Horizon.horizonX T))+upperError) := by
  let x := SpectralEntropy.Horizon.horizonX T
  let M := tailSize T x
  let b := a/1-1/x
  have hx : 0 < x := by dsimp [x]; linarith
  have hM : 0 < M := tailSize_pos T (by omega) x hx
  have hb : 0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ hx (by norm_num : (0:ℝ)<1)).mpr
    have h := (div_lt_iff₀ ha).mp hx2
    linarith
  have hb1 : b < 1 := by
    have h : 0 < 1/x := by positivity
    dsimp [b]; linarith
  obtain ⟨s,hs,hn,hF⟩ := random_tail_exists T (by omega) x hx
  let f := headTailPoint s
  let w : Option (Fin M) → ℝ := headTailWeight 1 b
  have hf : Injective f := headTail_injective s hs hn
  have hw : ∀ i, 0 < w i := headTail_positive M hM 1 b (by norm_num) hb hb1
  have hmass : ∑ i,w i = 1 := headTail_mass M hM 1 b
  refine ⟨atomicEntropy (finiteMix f w 1),⟨M,b,f,hM,hb,hb1,hf,?_,rfl⟩,?_⟩
  · intro j h1 hT'
    have h := headTail_fourier M hM s 1 b x (by norm_num) (by norm_num) hb hb1 hx j
      (by omega) (hF j h1 hT')
    apply h.trans
    have hα : (1-b)/x ≤ 1/x := by gcongr; linarith
    calc
      _ ≤ 1*(b+1/x) := by gcongr
      _ = a := by dsimp [b]; ring
  · rw [mix_entropy f w 1 (by norm_num) hf hw hmass]
    apply ENNReal.ofReal_le_ofReal
    change (∑ i : Option (Fin M), entropyTerm 1 (headTailWeight 1 b i)) ≤ _
    rw [headTail_entropy M hM 1 b (by norm_num) hb hb1]
    apply headTail_entropy_bound T hT x ((1-a)/1) b rfl hx1 hb hb1
    dsimp [b]
    ring

/-- Corollary 7: the conditional entropy infimum of the explicit
distinguished-atom equal-tail subclass has both sharp Eq. (2) bounds. -/
theorem cor7 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let x := SpectralEntropy.Horizon.horizonX T
      let c := (1-a)/1
      let l := ENNReal.ofReal (c*(x+2*Real.log x-Real.log (Real.log x))-
        SpectralEntropy.Horizon.lowerError a 1/1)
      let u := ENNReal.ofReal (c*(x+2*Real.log x)+upperError)
      l ≤ sInf (distinguishedEntropies T a) ∧
      sInf (distinguishedEntropies T a) ≤ u ∧ sInf (distinguishedEntropies T a) ≠ ⊤ := by
  obtain ⟨T₁,h₁⟩ := circle_sharp_second_order a 1 ha ha1 (by norm_num)
  obtain ⟨T₂,h₂⟩ := eventually_atTop.mp
    (horizonX_tendsto.eventually_ge_atTop (max 1 (1/a+1)))
  refine ⟨max (max T₁ T₂) 8,?_⟩
  intro T hT
  have hTL : T₁ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hTU : T₂ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hx := h₂ T hTU
  obtain ⟨h,hh,hu⟩ := distinguished_upper_witness T (le_trans (le_max_right _ _) hT)
    a ha ha1 ((le_max_left _ _).trans hx) (by linarith [(le_max_right _ _).trans hx])
  have hlo := (h₁ T hTL).1
  have hsub : entropyInfimum T a 1 ≤ sInf (distinguishedEntropies T a) :=
    le_sInf (fun h hh => sInf_le (distinguished_subset T a hh))
  have hup := (sInf_le hh).trans hu
  exact ⟨hlo.trans hsub,hup,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup⟩

#print axioms distinguished_subset
#print axioms distinguished_upper_witness
#print axioms cor7

/-- The atomic mass cannot exceed an eventual Fourier modulus ceiling. -/
theorem eventual_atomic_bound (μ : Measure UnitCircle) [IsProbabilityMeasure μ] (a : ℝ)
    (hF : ∀ᶠ j : ℕ in atTop, ‖circleFourier μ j‖ ≤ a) :
    atomMass μ ≤ a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  let d := max 1 N
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  by_contra! hbad
  let η := min (1/2:ℝ) ((atomMass μ-a)/2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbound (k : ℕ) (hk : 1 ≤ k) :=
    lemma2_stride μ ((alignL η-1)*alignM η^k) k d hd a η hη hη1 hk le_rfl
      (fun j hj => hN j ((le_max_right _ _).trans hj)) (picked μ k) (picked_card μ k)
  have hsum : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, weight μ j)
      atTop (𝓝 (atomMass μ)) := (weight_hasSum μ).tendsto_sum_nat
  have hlim : atomMass μ ≤ a+η := le_of_tendsto hsum
    (eventually_atTop.2 ⟨1,fun k hk => by
      rw [← picked_mass μ k]
      exact hbound k hk⟩)
  have hη' : η ≤ (atomMass μ-a)/2 := min_le_right _ _
  linarith

theorem circle_fourier_norm_le_one (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (n : ℕ) : ‖circleFourier μ n‖ ≤ 1 := by
  unfold circleFourier
  calc
    _ ≤ ∫ z : UnitCircle, ‖z.val^n‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by
      calc
        _ = ∫ _ : UnitCircle, (1:ℝ) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun z => by simp [norm_pow,z.property])
        _ = 1 := by simp

theorem cor8_limsup (μ : Measure UnitCircle) [IsProbabilityMeasure μ] :
    atomMass μ ≤ Filter.limsup (fun n : ℕ => ‖circleFourier μ n‖) atTop := by
  by_contra! hbad
  let a := (Filter.limsup (fun n : ℕ => ‖circleFourier μ n‖) atTop + atomMass μ)/2
  have ha : Filter.limsup (fun n : ℕ => ‖circleFourier μ n‖) atTop < a := by
    dsimp [a]
    linarith
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => ‖circleFourier μ n‖) :=
    ⟨1, eventually_map.2 (Eventually.of_forall (circle_fourier_norm_le_one μ))⟩
  have hf := (eventually_lt_of_limsup_lt ha hbdd).mono fun n h => h.le
  have h := eventual_atomic_bound μ a hf
  dsimp [a] at h
  linarith

#print axioms eventual_atomic_bound
#print axioms circle_fourier_norm_le_one
#print axioms cor8_limsup

/-- Every atomic mass in [0,1] attains the limiting lower bound. -/
theorem cor8_sharp (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧ atomMass μ = p ∧
      (∀ n : ℕ, 0 < n → ‖circleFourier μ n‖ = p) ∧
      Filter.limsup (fun n : ℕ => ‖circleFourier μ n‖) atTop = p := by
  by_cases h : p = 0
  · subst p
    have ha : atomMass haar = 0 := by
      unfold atomMass
      have hz : atomSet haar = ∅ := by
        ext z
        simp [atomSet]
      simp [hz]
    refine ⟨haar,inferInstance,ha,?_,?_⟩
    · intro n hn
      rw [haar_fourier_zero n hn,norm_zero]
    · rw [limsup_congr (u := fun n : ℕ => ‖circleFourier haar n‖)
          (v := fun _ => (0:ℝ)) (eventually_atTop.2 ⟨1,fun n hn => by
            rw [haar_fourier_zero n (by omega),norm_zero]⟩),limsup_const]
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
    let f : Unit → UnitCircle := fun _ => circleBase
    let w : Unit → ℝ := fun _ => p
    have hf : Injective f := fun _ _ _ => Subsingleton.elim _ _
    have hw : ∀ i, 0 < w i := fun _ => hp'
    have hs : ∑ i,w i = p := by simp [w]
    have hnorm (n : ℕ) (hn : 0 < n) : ‖circleFourier (finiteMix f w p) n‖ = p := by
      rw [mix_fourier f w p (fun _ => hp) hp1 n hn]
      simp [f,w,circleBase,abs_of_nonneg hp]
    refine ⟨finiteMix f w p,mix_probability f w p (fun _ => hp) hs hp1,
      mix_atomMass f w p hf hw hs,hnorm,?_⟩
    rw [limsup_congr (u := fun n : ℕ => ‖circleFourier (finiteMix f w p) n‖)
      (v := fun _ => p) (eventually_atTop.2 ⟨1,fun n hn => hnorm n (by omega)⟩),limsup_const]

#print axioms cor8_sharp

end
end SpectralEntropy.Finite
