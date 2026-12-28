module

public import SpectralEntropy.CountBound
public import SpectralEntropy.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory Matrix
namespace SpectralEntropy.Composition
noncomputable section

def hweight (w : ℕ → ℝ) (p : ℝ) : ℝ := ∑' i, -(w i * Real.log (w i/p))
def head (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w i
def tail (w : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℕ → ℝ := fun i => w (i+k)/r

theorem tail_mass (w : ℕ → ℝ) (p : ℝ) (hs : HasSum w p) (k₀ : ℕ) :
    HasSum (fun i => w (i+k₀)) (p-head w k₀) := by
  have ht := (summable_nat_add_iff k₀).mpr hs.summable
  have he := hs.summable.sum_add_tsum_nat_add k₀
  rw [hs.tsum_eq] at he
  convert ht.hasSum using 1
  unfold head
  linarith

theorem tail_normalization (w : ℕ → ℝ) (p : ℝ) (hs : HasSum w p)
    (k₀ : ℕ) (hr : 0 < p-head w k₀) :
    HasSum (tail w k₀ (p-head w k₀)) 1 := by
  have ht := (tail_mass w p hs k₀).div_const (p-head w k₀)
  change HasSum (fun i => w (i+k₀)/(p-head w k₀)) 1
  rw [div_self hr.ne'] at ht
  exact ht

theorem tail_rescale (w : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w p)
    (he : Summable fun i => -(w i * Real.log (w i/p))) (k₀ : ℕ)
    (hr : 0 < p-head w k₀) :
    Summable (fun i => -(tail w k₀ (p-head w k₀) i *
      Real.log (tail w k₀ (p-head w k₀) i))) ∧
    (p-head w k₀) * SpectralEntropy.Count.entropy (tail w k₀ (p-head w k₀)) ≤ hweight w p := by
  let r := p-head w k₀
  have hr0 : 0 < r := hr
  let v := tail w k₀ r
  let e := fun i => -(w i * Real.log (w i/p))
  have hhead : 0 ≤ head w k₀ := Finset.sum_nonneg fun i _ => hw i
  have hrp : r ≤ p := by dsimp [r]; linarith
  have hlog : 0 ≤ Real.log (p/r) := Real.log_nonneg ((one_le_div hr).mpr hrp)
  have hmass := tail_mass w p hs k₀
  have ht := hmass.summable
  have hes : Summable (fun i => e (i+k₀)) := (summable_nat_add_iff k₀).mpr he
  have hpoint (i : ℕ) : e (i+k₀) =
      r * (-(v i * Real.log (v i))) + w (i+k₀)*Real.log (p/r) := by
    by_cases hz : w (i+k₀) = 0
    · simp [e,v,tail,hz]
    · have h1 : Real.log (v i) = Real.log (w (i+k₀)) - Real.log r := by
        exact Real.log_div hz hr0.ne'
      rw [h1, Real.log_div hp.ne' hr0.ne']
      change -(w (i+k₀) * Real.log (w (i+k₀)/p)) =
        r * -(w (i+k₀)/r * (Real.log (w (i+k₀)) - Real.log r)) +
          w (i+k₀)*(Real.log p-Real.log r)
      rw [Real.log_div hz hp.ne']
      field_simp [hr0.ne']
      ring
  have hent : Summable (fun i => -(v i * Real.log (v i))) := by
    apply ((hes.sub (ht.mul_right (Real.log (p/r)))).div_const r).congr
    intro i
    rw [hpoint]
    field_simp [hr0.ne']
    ring
  refine ⟨hent, ?_⟩
  have hsplit := he.sum_add_tsum_nat_add k₀
  change (∑ i ∈ Finset.range k₀, e i) + (∑' i, e (i+k₀)) = hweight w p at hsplit
  have hsplit' : (∑' i, e (i+k₀)) = r * SpectralEntropy.Count.entropy v + r * Real.log (p/r) := by
    simp_rw [hpoint]
    rw [(hent.mul_left r).tsum_add (ht.mul_right (Real.log (p/r))), tsum_mul_left, tsum_mul_right, hmass.tsum_eq]
    rfl
  have hheadE : 0 ≤ ∑ i ∈ Finset.range k₀, e i := by
    apply Finset.sum_nonneg
    intro i _
    have hwi : w i ≤ p := by rw [← hs.tsum_eq]; exact hs.summable.le_tsum i (fun j _ => hw j)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i)
      (Real.log_nonpos (div_nonneg (hw i) hp.le) ((div_le_one hp).mpr hwi)))
  rw [hsplit'] at hsplit
  have hh := mul_nonneg hr.le hlog
  change r * SpectralEntropy.Count.entropy v ≤ _
  linarith

def doubled (v : ℕ → ℝ) : ℕ ⊕ ℕ → ℝ :=
    Sum.elim (fun i => v i/2) (fun i => v i/2)

def doublePhase {ι : Type*} (t : ι → ℕ → ℝ) (n : ι) : ℕ ⊕ ℕ → ℝ :=
    Sum.elim (t n) (fun i => -(t n i))

theorem doubled_mass (v : ℕ → ℝ) (hs : HasSum v 1) : HasSum (doubled v) 1 := by
  have h : HasSum (fun i => v i/2) ((1:ℝ)/2) := hs.div_const 2
  have h1 : HasSum (doubled v ∘ Sum.inl) ((1:ℝ)/2) := h
  have h2 : HasSum (doubled v ∘ Sum.inr) ((1:ℝ)/2) := h
  convert h1.sum h2 using 1; norm_num

theorem doubled_entropy (v : ℕ → ℝ) (_hv : ∀ i, 0 ≤ v i)
    (hs : HasSum v 1) (he : Summable (fun i => -(v i * Real.log (v i)))) :
    Summable (fun i => -(doubled v i * Real.log (doubled v i))) ∧
    SpectralEntropy.Count.entropy (doubled v) = SpectralEntropy.Count.entropy v + Real.log 2 := by
  have hpoint (i : ℕ) : -(v i/2 * Real.log (v i/2)) =
      (-(v i * Real.log (v i)) + v i * Real.log 2)/2 := by
    by_cases hz : v i = 0
    · simp [hz]
    · rw [Real.log_div hz (by norm_num)]
      ring
  have hhalf : HasSum (fun i => -(v i/2 * Real.log (v i/2)))
      ((SpectralEntropy.Count.entropy v + Real.log 2)/2) := by
    have h := (he.hasSum.add (hs.mul_right (Real.log 2))).div_const 2
    simp only [one_mul] at h
    change HasSum _ ((∑' i, -(v i * Real.log (v i)) + Real.log 2)/2)
    convert h using 1
    funext i
    exact hpoint i
  let f := fun i => -(doubled v i * Real.log (doubled v i))
  have h₁ : HasSum (f ∘ Sum.inl) ((SpectralEntropy.Count.entropy v + Real.log 2)/2) := hhalf
  have h₂ : HasSum (f ∘ Sum.inr) ((SpectralEntropy.Count.entropy v + Real.log 2)/2) := hhalf
  have h := h₁.sum h₂
  refine ⟨h.summable, ?_⟩
  change (∑' i, f i) = _
  rw [h.tsum_eq]
  ring

/-- Probability supremum bound for the doubled tail. -/
theorem doubled_qmax (v : ℕ → ℝ) (B : ℝ) (h : ∀ i, v i ≤ B) :
    sSup (Set.range (doubled v)) ≤ B/2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact (div_le_div_iff_of_pos_right (by norm_num : 0 < (2:ℝ))).mpr (h i)
  | inr i => exact (div_le_div_iff_of_pos_right (by norm_num : 0 < (2:ℝ))).mpr (h i)

/-- A countable weighted collection of real spectral phases. -/
def atomic (w θ : ℕ → ℝ) : Measure ℝ :=
    Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (θ i))

theorem atomic_mass (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hs : HasSum w p) :
    atomic w θ Set.univ = ENNReal.ofReal p := by
  simp only [atomic, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hs.summable, hs.tsum_eq]

theorem atomic_integral (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ t, f t ∂atomic w θ = ∑' i, w i * f (θ i) := by
  unfold atomic
  rw [integral_sum_dirac (fun i => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]

theorem cos_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) :
    Integrable (fun θ => Real.cos (u*θ)) ν := by
  apply (integrable_const (1:ℝ) (μ := ν)).mono
    (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u*θ)

theorem scaled_cos_summable (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (u : ℝ) :
    Summable (fun i => w i * Real.cos (u*θ i)) := by
  apply Summable.of_norm_bounded hs
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (u*θ i)) (hw i)

theorem doubled_phase_rep {N : ℕ} (v θ : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : HasSum v 1) (n : Fin N → ℝ) (i j : Fin N) :
    ((SpectralEntropy.Phase.measureGram (atomic v θ) (fun j t => n j * t) i j : ℝ) : ℂ) =
      ∑' l, conj (SpectralEntropy.Count.spectralZ (doubled v) (doublePhase (fun j l => n j * θ l)) i l) *
        SpectralEntropy.Count.spectralZ (doubled v) (doublePhase (fun j l => n j * θ l)) j l := by
  let q := doubled v
  let φ := doublePhase (fun j l => n j * θ l)
  have hq : ∀ l, 0 ≤ q l := by
    intro l
    cases l with
    | inl a => exact div_nonneg (hv a) (by norm_num)
    | inr a => exact div_nonneg (hv a) (by norm_num)
  let f := fun l => (q l : ℂ)*conj (SpectralEntropy.Count.expPhase φ i l)*SpectralEntropy.Count.expPhase φ j l
  have hf : Summable f := by
    apply Summable.of_norm_bounded (doubled_mass v hs).summable
    intro l
    simp only [f, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq l)]
    change q l * ‖SpectralEntropy.Count.expPhase φ i l‖ * ‖SpectralEntropy.Count.expPhase φ j l‖ ≤ q l
    simp [SpectralEntropy.Count.expPhase, Complex.norm_exp_ofReal_mul_I]
  have h₁ : Summable (f ∘ Sum.inl) := hf.comp_injective Sum.inl_injective
  have h₂ : Summable (f ∘ Sum.inr) := hf.comp_injective Sum.inr_injective
  have hre : (∑' l, conj (SpectralEntropy.Count.spectralZ q φ i l) *
      SpectralEntropy.Count.spectralZ q φ j l) = ∑' l, f l :=
    tsum_congr (SpectralEntropy.Count.spectralZ_gram_entry q hq φ i j)
  change ((SpectralEntropy.Phase.measureGram (atomic v θ) (fun j t => n j * t) i j : ℝ) : ℂ) =
    ∑' l, conj (SpectralEntropy.Count.spectralZ q φ i l)*SpectralEntropy.Count.spectralZ q φ j l
  rw [hre]
  have hsum := h₁.tsum_add h₂
  simp only [Function.comp_apply] at hsum
  rw [h₁.tsum_sum h₂, ← hsum]
  change ((∫ ω, Real.cos (n i*ω-n j*ω) ∂atomic v θ : ℝ) : ℂ) = _
  rw [atomic_integral v θ hv, Complex.ofReal_tsum]
  apply tsum_congr
  intro l
  change ((v l * Real.cos (n i * θ l-n j*θ l) : ℝ) : ℂ) = f (Sum.inl l) + f (Sum.inr l)
  have hexp (s t : ℝ) :
      conj (Complex.exp ((s : ℂ)*Complex.I))*Complex.exp ((t : ℂ)*Complex.I) =
        Complex.exp (((t-s : ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp
    ring
  simp only [f,q,φ,doubled,doublePhase,Sum.elim_inl,Sum.elim_inr,SpectralEntropy.Count.expPhase]
  rw [mul_assoc, mul_assoc, hexp, hexp]
  simp only [Complex.ofReal_mul, Complex.ofReal_div,
    Complex.exp_mul_I, Complex.ofReal_cos]
  rw [show n j * θ l - n i * θ l = -(n i * θ l - n j * θ l) by ring,
    show -(n j * θ l) - -(n i * θ l) = n i * θ l - n j * θ l by ring]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  norm_num
  ring

/-- Exact scalar admissibility of the residual parameters under the explicit head bound. -/
theorem residual_parameters (x a p b : ℝ) (hx : 1 ≤ x) (ha : 0 < a) (hap : a < p)
    (hp : p ≤ 1) (hb : 0 ≤ b)
    (hbnd : b-a ≤ 1/(3*x)) (hx1 : 2/(3*(p-a)) < x) (hx2 : 2/(1-a) < x) :
    (p-a)/2 < p-b ∧ (1-a)/2 ≤ 1-b ∧ b < 1 ∧
    0 < (p-b)/(1-b) ∧ (p-b)/(1-b) ≤ 1 ∧ (p-a)/2 ≤ (p-b)/(1-b) ∧
    0 < (max (a-b) 0 + 1/x)/(1-b) ∧ (max (a-b) 0 + 1/x)/(1-b) < 1 := by
  have hxp : 0 < x := by linarith
  have hgap : 0 < 1-a := by linarith
  have hr := SpectralEntropy.Phase.tail_positive x a p b (by linarith) hxp hx1 hbnd
  have hlarge := (div_lt_iff₀ hgap).mp hx2
  have hsmall : 1/x < (1-a)/2 := by
    apply (div_lt_iff₀ hxp).mpr
    nlinarith
  have hfrac : 1/(3*x) ≤ 1/x := by
    exact div_le_div_of_nonneg_left (by norm_num) hxp (by linarith)
  have hα : 0 < 1-b := by linarith
  have hαlb : (1-a)/2 ≤ 1-b := by linarith
  have hr0 : 0 < p-b := by linarith
  refine ⟨hr,hαlb,by linarith,div_pos hr0 hα,(div_le_one hα).mpr (by linarith),?_,?_,?_⟩
  · apply (le_div_iff₀ hα).mpr
    have h := mul_le_mul_of_nonneg_left (show 1-b ≤ 1 by linarith) (show 0 ≤ (p-a)/2 by linarith)
    linarith
  · positivity
  · apply (div_lt_one hα).mpr
    rcases le_total 0 (a-b) with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith

def gramExponent (N : ℕ) (δ : ℝ) : ℕ :=
    ⌈(1 + Real.log (N : ℝ)/Real.log (1/δ))/2⌉₊

theorem gram_exponent_scale (N : ℕ) (hN : 0 < N) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 ≤ gramExponent N δ ∧ (N : ℝ)*δ^(2*gramExponent N δ-1) ≤ 1 := by
  let ell := Real.log (1/δ)
  let k := gramExponent N δ
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl : 0 < ell := Real.log_pos ((lt_div_iff₀ hδ₀).mpr (by linarith))
  have hln := Real.log_nonneg hN1
  have hk : (1 + Real.log (N : ℝ)/ell)/2 ≤ (k : ℝ) := Nat.le_ceil _
  have hnon : 0 ≤ Real.log (N : ℝ)/ell := div_nonneg hln hl.le
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < (k : ℝ) from hkpos)
  have hexp : (↑(2*k-1) : ℝ) = 2*(k : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hmul : Real.log (N : ℝ) ≤ (2*(k : ℝ)-1)*ell := by
    apply (div_le_iff₀ hl).mp
    linarith
  have hle : Real.log (1/δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  refine ⟨hk1,?_⟩
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul hNp.ne' (pow_ne_zero _ hδ₀.ne'), Real.log_pow, hexp, Real.log_one]
  dsimp [ell] at hmul
  rw [hle] at hmul
  linarith


/-- Finite positive remainder mass after the sorted atomic head is removed. -/
def residual (w θ : ℕ → ℝ) (k₀ : ℕ) (p : ℝ) (σ : Measure ℝ) : Measure ℝ :=
    atomic (fun i => w (i+k₀)) (fun i => θ (i+k₀)) + ENNReal.ofReal (1-p) • σ

theorem residual_mass (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ)
    (hp : p ≤ 1) (hs : HasSum w p) (k₀ : ℕ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] :
    residual w θ k₀ p σ Set.univ = ENNReal.ofReal (1-head w k₀) := by
  have hhead : head w k₀ ≤ p := by
    unfold head
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => hw j)
  simp only [residual, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [atomic_mass _ _ (fun i => hw (i+k₀)) _ (tail_mass w p hs k₀),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hhead) (sub_nonneg.mpr hp)]
  congr 1
  ring

/-- The actual mixed real Fourier moment equals the finite head plus residual integral.
The atomless requirement is not needed for this algebraic identity. -/
theorem moment_split (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : p ≤ 1) (hs : HasSum w p) (k₀ : ℕ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (u : ℝ) :
    SpectralEntropy.Phase.moment (residual w θ k₀ p σ) id (fun i : Fin k₀ => w i.val)
      (fun i : Fin k₀ => θ i.val) u =
    (∑' i, w i * Real.cos (u*θ i)) + (1-p)* ∫ t, Real.cos (u*t) ∂σ := by
  let ν := atomic (fun i => w (i+k₀)) (fun i => θ (i+k₀))
  have hνfin : IsFiniteMeasure ν := ⟨by
    change atomic _ _ Set.univ < ⊤
    rw [atomic_mass _ _ (fun i => hw (i+k₀)) _ (tail_mass w p hs k₀)]
    exact ENNReal.ofReal_lt_top⟩
  have hσfin : IsFiniteMeasure (ENNReal.ofReal (1-p) • σ) :=
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  unfold SpectralEntropy.Phase.moment residual
  simp only [id_eq]
  change (∑ i : Fin k₀, w i.val * Real.cos (u*θ i.val)) +
    ∫ t, Real.cos (u*t) ∂(ν + ENNReal.ofReal (1-p) • σ) = _
  rw [integral_add_measure (cos_integrable ν u) (cos_integrable _ u),
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hp), smul_eq_mul]
  dsimp only [ν]
  rw [atomic_integral _ _ (fun i => hw (i+k₀)), Fin.sum_univ_eq_sum_range (fun i => w i * Real.cos (u*θ i))]
  rw [← add_assoc, (scaled_cos_summable w θ hw hs.summable u).sum_add_tsum_nat_add k₀]

/-- Countable tail and the remaining probability component form a positive mixture of Gram matrices.
Works at p=1, without division by 1-p. -/
theorem residual_gram_mix {N : ℕ} (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : p ≤ 1) (hs : HasSum w p) (k₀ : ℕ) (hr : 0 < p-head w k₀)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (n : Fin N → ℝ) :
    SpectralEntropy.Phase.measureGram (residual w θ k₀ p σ) (fun i t => n i*t) =
      (p-head w k₀) • SpectralEntropy.Phase.measureGram (atomic (tail w k₀ (p-head w k₀))
        (fun i => θ (i+k₀))) (fun i t => n i*t) +
      (1-p) • SpectralEntropy.Phase.measureGram σ (fun i t => n i*t) := by
  let ν := atomic (fun i => w (i+k₀)) (fun i => θ (i+k₀))
  have hνfin : IsFiniteMeasure ν := ⟨by
    change atomic _ _ Set.univ < ⊤
    rw [atomic_mass _ _ (fun i => hw (i+k₀)) _ (tail_mass w p hs k₀)]
    exact ENNReal.ofReal_lt_top⟩
  have hσfin : IsFiniteMeasure (ENNReal.ofReal (1-p) • σ) :=
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  ext i j
  simp only [SpectralEntropy.Phase.measureGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    residual, ← sub_mul]
  change (∫ t, Real.cos ((n i-n j)*t) ∂(ν + ENNReal.ofReal (1-p) • σ)) = _
  rw [integral_add_measure (cos_integrable ν _) (cos_integrable _ _),
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hp), smul_eq_mul]
  dsimp only [ν]
  rw [atomic_integral _ _ (fun i => hw (i+k₀)),
    atomic_integral (tail w k₀ (p-head w k₀)) _ (fun i => div_nonneg (hw (i+k₀)) hr.le)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold tail
  field_simp [hr.ne']

/-- Lower factorial logarithm without any asymptotic hypothesis. -/
theorem log_factorial_lower (k : ℕ) :
    (k : ℝ)*Real.log (k : ℝ) - k ≤ Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    · have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : (0:ℝ) < (n:ℝ)+1 := by positivity
      have hl := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
      rw [Real.log_div hn1.ne' hn0.ne'] at hl
      have he : ((n:ℝ)+1)/n-1 = 1/(n:ℝ) := by field_simp; ring
      rw [he] at hl
      have hm := mul_le_mul_of_nonneg_left hl hn0.le
      have hsimp : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
      rw [hsimp] at hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      nlinarith


/-- The linked finite-horizon lower bound in the real-phase model.
Phase selects the sample indices and supplies G. The measure mixture,
tail normalization and double-label representation are proved above.
The actual Count Lemma 6 (and transitively Gram Lemmas 4,5) is invoked.
No asymptotic equivalence, factor-of-order estimate, or entropy inequality
is postulated here. -/
theorem linked_finite_lower (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsort : Antitone w) (p a x : ℝ) (ha : 0 < a) (hap : a < p)
    (hp : p ≤ 1) (hs : HasSum w p)
    (he : Summable (fun i => -(w i * Real.log (w i/p))))
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (T k₀ m N : ℕ) (hk₀ : 1 ≤ k₀) (hm : 2 ≤ m) (hcap : m^k₀*N ≤ T+1)
    (hx : 1 ≤ x) (hN : 4*x ≤ N) (hangle : 2*Real.pi*Real.sqrt x ≤ m)
    (hx1 : 2/(3*(p-a)) < x) (hx2 : 2/(1-a) < x)
    (hFourier : ∀ u : ℕ, 1 ≤ u → u ≤ T →
        (∑' i, w i * Real.cos ((u : ℝ)*θ i)) + (1-p)* ∫ t, Real.cos ((u : ℝ)*t) ∂σ ≤ a) :
    let b := head w k₀
    let r := p-b
    let β := r/(1-b)
    let δ := (max (a-b) 0 + 1/x)/(1-b)
    let k := gramExponent N δ
    r * (Real.log ((N:ℝ)/4)/(k:ℝ) + 2*Real.log β +
      Real.log (k:ℝ) - 1 - ((k:ℝ)-1)/2*(p/(2*r*k₀)) - Real.log 2) ≤ hweight w p := by
  dsimp only
  let b := head w k₀
  let r := p-b
  let α := 1-b
  let β := r/α
  let δ := (max (a-b) 0 + 1/x)/α
  let k := gramExponent N δ
  change r * (Real.log ((N:ℝ)/4)/(k:ℝ) + 2*Real.log β +
      Real.log (k:ℝ) - 1 - ((k:ℝ)-1)/2*(p/(2*r*k₀)) - Real.log 2) ≤ _
  have hp0 : 0 < p := by linarith
  have hxp : 0 < x := by linarith
  have hNpos : 0 < N := by
    have hn : (0:ℝ) < N := by linarith
    exact_mod_cast hn
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => hw i
  have hang := SpectralEntropy.Phase.angle_scale x m hxp hangle
  let ν := residual w θ k₀ p σ
  have hmass := residual_mass w θ hw p hp hs k₀ σ
  have hνfin : IsFiniteMeasure ν := ⟨by change residual w θ k₀ p σ Set.univ < ⊤; rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hhead : b ≤ p := by
    dsimp [b,head]
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => hw j)
  have hmassReal : ν.real Set.univ = α := by
    rw [measureReal_def]
    change (residual w θ k₀ p σ Set.univ).toReal = α
    rw [hmass, ENNReal.toReal_ofReal (by dsimp [b,α] at *; linarith)]
  have hFin : (∑ i : Fin k₀, w i.val) = b := Fin.sum_univ_eq_sum_range w k₀
  have htotal : (∑ i : Fin k₀, w i.val) + ν.real Set.univ = 1 := by rw [hFin, hmassReal]; dsimp [α]; ring
  obtain ⟨n, _hn, h11, hnorm⟩ := SpectralEntropy.Phase.fourier_phase_bounds ν id measurable_id
    hNpos hm hcap (fun i => θ i.val) (fun i => w i.val) (fun i => hw i.val)
    htotal a (fun u hu hT => by
      rw [show ν = residual w θ k₀ p σ by rfl, moment_split w θ hw p hp hs k₀ σ]
      exact hFourier u hu hT)
  rw [hFin] at h11
  have hbnd := SpectralEntropy.Phase.head_excess_bound x a b m N hx ha.le (by linarith) hb0 hN hang h11
  obtain ⟨hr, hαlb, hb1, hβ0, hβ1, _hβlb, hδ0, hδ1⟩ :=
    residual_parameters x a p b hx ha hap hp hb0 hbnd hx1 hx2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hβ0' : 0 < β := hβ0
  have hβ1' : β ≤ 1 := hβ1
  have hδ0' : 0 < δ := hδ0
  have hδ1' : δ < 1 := hδ1
  obtain ⟨G,hG,hGd,hGrep,hGoff⟩ := hnorm x hxp hang (by rw [hFin]; exact hb1)
  let v := tail w k₀ r
  let θt := fun i => θ (i+k₀)
  let tn : Fin N → ℝ := fun i => (n i).val
  have hv : ∀ i, 0 ≤ v i := fun i => div_nonneg (hw (i+k₀)) hr0.le
  have hvsum : HasSum v 1 := tail_normalization w p hs k₀ hr0
  have hvmass := atomic_mass v θt hv 1 hvsum
  have hvfin : IsFiniteMeasure (atomic v θt) := ⟨by rw [hvmass]; exact ENNReal.ofReal_lt_top⟩
  let A := SpectralEntropy.Phase.measureGram (atomic v θt) (fun i t => tn i*t)
  let C := SpectralEntropy.Phase.measureGram σ (fun i t => tn i*t)
  have hA : A.PosSemidef := SpectralEntropy.Phase.measureGram_psd _ _ (fun i => measurable_const.mul measurable_id)
  have hC : C.PosSemidef := SpectralEntropy.Phase.measureGram_psd _ _ (fun i => measurable_const.mul measurable_id)
  have hAd : ∀ i, A i i = 1 := by
    intro i
    change SpectralEntropy.Phase.measureGram (atomic v θt) (fun i t => tn i*t) i i = 1
    rw [SpectralEntropy.Phase.measureGram_diag, measureReal_def, hvmass]
    norm_num
  have hCd : ∀ i, C i i = 1 := by
    intro i
    change SpectralEntropy.Phase.measureGram σ (fun i t => tn i*t) i i = 1
    rw [SpectralEntropy.Phase.measureGram_diag, measureReal_def, measure_univ]
    norm_num
  have hmix : G = β • A + (1-β) • C := by
    ext i j
    rw [hGrep i j, hFin]
    have hR := congrFun (congrFun (residual_gram_mix w θ hw p hp hs k₀ hr0 σ tn) i) j
    change (∫ t, Real.cos (tn i*t-tn j*t) ∂ν) = r*A i j+(1-p)*C i j at hR
    change (∫ t, Real.cos (tn i*t-tn j*t) ∂ν) / α = _
    rw [hR]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, β]
    have hαeq : α = r+(1-p) := by dsimp [α,r]; ring
    field_simp [hα0.ne']
    nlinarith
  obtain ⟨hk,hscale⟩ := gram_exponent_scale N hNpos δ hδ0' hδ1'
  have hk' : 1 ≤ k := hk
  have hscale' : (N:ℝ)*δ^(2*k-1) ≤ 1 := hscale
  obtain ⟨hve, hrescale⟩ := tail_rescale w p hp0 hw hs he k₀ hr0
  have hve' : Summable (fun i => -(v i * Real.log (v i))) := hve
  have hwlower : r * SpectralEntropy.Count.entropy v ≤ hweight w p := hrescale
  obtain ⟨hqe,hent⟩ := doubled_entropy v hv hvsum hve'
  let q := doubled v
  let φ := doublePhase (fun j i => tn j * θt i)
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    cases i with
    | inl i => exact div_nonneg (hv i) (by norm_num)
    | inr i => exact div_nonneg (hv i) (by norm_num)
  have hqsum : HasSum q 1 := doubled_mass v hvsum
  have hrep : ∀ i j, (A i j : ℂ) = ∑' l, conj (SpectralEntropy.Count.spectralZ q φ i l)*SpectralEntropy.Count.spectralZ q φ j l :=
    doubled_phase_rep v θt hv hvsum tn
  have hoff : ∀ i j, i ≠ j → G i j ≤ δ := by
    intro i j hij
    have h := (hGoff i j hij).2
    rw [hFin] at h
    exact h
  have hL := SpectralEntropy.Count.lemma6 hNpos hk' A C G hA hC hG hAd hCd hGd β
    hβ0' hβ1' hmix δ hδ0' hδ1' hoff hscale' q hq hqsum hqe φ hrep
  have hk₀p : 0 < (k₀ : ℝ) := by exact_mod_cast (show 0 < k₀ by omega)
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hvbound : ∀ i, v i ≤ p/(r*(k₀:ℝ)) := by
    intro i
    have h := (SpectralEntropy.Phase.tail_weight_bound w hw hsort p hs k₀ (by omega) (i+k₀) (by omega)).2
    change w (i+k₀)/r ≤ _
    apply (div_le_div_iff₀ hr0 (by positivity)).mpr
    have h' := (le_div_iff₀ hk₀p).mp h
    nlinarith [mul_le_mul_of_nonneg_right h' hr0.le]
  have hqmax := doubled_qmax v (p/(r*(k₀:ℝ))) hvbound
  have heq : p/(r*(k₀:ℝ))/2 = p/(2*r*k₀) := by ring
  rw [heq] at hqmax
  have hkcoef : 0 ≤ ((k:ℝ)-1)/2 := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
    linarith
  have hmul := mul_le_mul_of_nonneg_left hqmax hkcoef
  have hfact := log_factorial_lower k
  have hfact' : Real.log (k:ℝ)-1 ≤ Real.log (k.factorial:ℝ)/(k:ℝ) := by
    apply (le_div_iff₀ hkp).mpr
    linarith [mul_comm (k:ℝ) (Real.log (k:ℝ))]
  rw [show SpectralEntropy.Count.entropy q = SpectralEntropy.Count.entropy v + Real.log 2 from hent] at hL
  have hL' : Real.log ((N:ℝ)/4)/(k:ℝ) + 2*Real.log β +
      Real.log (k:ℝ) - 1 - ((k:ℝ)-1)/2*(p/(2*r*k₀)) - Real.log 2 ≤ SpectralEntropy.Count.entropy v := by
    change sSup (Set.range q) ≤ p/(2*r*k₀) at hqmax
    have hmul' := mul_le_mul_of_nonneg_left hqmax hkcoef
    linarith
  exact (mul_le_mul_of_nonneg_left hL' hr0.le).trans hwlower


/-- Exact identity for the logarithmic Gram-power scale. -/
theorem ell_identity (x s α : ℝ) (hx : 0 < x) (hα : 0 < α) :
    Real.log (1 / ((max s 0 + 1/x)/α)) =
      Real.log x - Real.log (1+x*max s 0) + Real.log α := by
  have hs : 0 ≤ max s 0 := le_max_right _ _
  have h1 : 0 < max s 0 + 1/x := by positivity
  have h2 : 0 < 1+x*max s 0 := by positivity
  have he : max s 0 + 1/x = (1+x*max s 0)/x := by field_simp; ring
  rw [one_div, Real.log_inv, Real.log_div h1.ne' hα.ne', he, Real.log_div h2.ne' hx.ne']
  ring

/-- The convex deficit bound, using the supporting line at y=1.
This is the universal p≤1 constant, not a claim of the exact p-dependent minimizer. -/
theorem deficit_floor (p y : ℝ) (_hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) :
    1-2*Real.log 2 ≤ y - 2*p*Real.log (1+y) := by
  have hpos : 0 < 1+y := by positivity
  have hlog : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  have h := Real.log_le_sub_one_of_pos (div_pos hpos (show (0:ℝ)<2 by norm_num))
  rw [Real.log_div hpos.ne' (by norm_num)] at h
  have hp' := mul_le_mul_of_nonneg_right hp1 hlog
  nlinarith

def D (x : ℝ) : ℝ := 2*Real.log x - Real.log (Real.log x)

theorem D_bounds (x : ℝ) (hx : 1 ≤ Real.log x) (hx0 : 0 < x) :
    0 ≤ D x ∧ D x ≤ 2*x := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith)
  have hn := Real.log_nonneg hx
  have hlx := Real.log_le_sub_one_of_pos hx0
  unfold D
  constructor <;> linarith

/-- Exact closing of the manuscript's two-case deficit optimization.
Given inequality (13) with explicit nonnegative error C, the desired
weighted lower bound follows with error C+1, uniformly over s. -/
theorem deficit_finish (p d s x C H : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (_hd : 0 < d) (_hr0 : 0 ≤ d+s) (hr1 : d+s ≤ p)
    (hx : 0 < x) (hlx : 1 ≤ Real.log x) (hC : 0 ≤ C)
    (hs : -(1/(3*x)) ≤ s)
    (h13 : (d+s)*(x+D x-2*Real.log (1+x*max s 0)-C) ≤ H) :
    d*(x+D x) - C - 1 ≤ H := by
  have ⟨hD0,hD1⟩ := D_bounds x hlx hx
  have hr := hr1.trans hp1
  have hterm : (d+s)*C ≤ C := by simpa using mul_le_mul_of_nonneg_right hr hC
  by_cases hs0 : s ≤ 0
  · rw [max_eq_right hs0, mul_zero, add_zero, Real.log_one] at h13
    have hsx : -(1:ℝ)/3 ≤ s*x := by
      have h := mul_le_mul_of_nonneg_right hs hx.le
      have he : -(1/(3*x))*x = -(1:ℝ)/3 := by field_simp
      rw [he] at h
      exact h
    have hD : s*(2*x) ≤ s*D x := mul_le_mul_of_nonpos_left hD1 hs0
    nlinarith
  · have hsp : 0 ≤ s := le_of_not_ge hs0
    rw [max_eq_left hsp] at h13
    have hy : 0 ≤ x*s := mul_nonneg hx.le hsp
    have hl := Real.log_nonneg (show 1 ≤ 1+x*s by linarith)
    have hmin := deficit_floor p (x*s) hp hp1 hy
    have hln2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hr1 hl
    have hsd := mul_nonneg hsp hD0
    nlinarith

/-- The branch excluded by the near-minimum cutoff (10) already exceeds
the required weighted lower asymptotic expression, for x≥e. -/
theorem cutoff_excluded (d x H : ℝ) (hd : 0 ≤ d) (hl : 1 ≤ Real.log x)
    (h : d*x+(2*d+1)*Real.log x ≤ H) :
    d*(x+D x) ≤ H := by
  have hn := Real.log_nonneg hl
  have hm := mul_nonneg hd hn
  unfold D
  nlinarith

/-- Scalar reduction of the linked finite bound to the final order.
L, E and Q are explicit nonnegative errors in the log(k), Gram ratio and
weighted qmax estimates. Their uniform boundedness for the manuscript's
choice of T-dependent scales is not assumed to be proved by this theorem. -/
theorem asymptotic_scalar_reduction (p a b x k N k₀ H L E Q : ℝ)
    (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) (hb : 0 ≤ b)
    (hr : 0 < p-b) (hα : (1-a)/2 ≤ 1-b)
    (hβ : (p-a)/2 ≤ (p-b)/(1-b))
    (hx : 0 < x) (hlx : 1 ≤ Real.log x) (hs : b-a ≤ 1/(3*x))
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hlogk : x-Real.log (Real.log x)-L ≤ Real.log k)
    (hRatio : 2 * Real.log (1/((max (a-b) 0 + 1/x)/(1-b))) - E ≤ Real.log (N/4)/k)
    (hPenalty : (k-1)/2*(p/(2*(p-b)*k₀)) ≤ Q)
    (hfinite : (p-b)*(Real.log (N/4)/k+2*Real.log ((p-b)/(1-b))+
      Real.log k-1-(k-1)/2*(p/(2*(p-b)*k₀))-Real.log 2) ≤ H) :
    (p-a)*(x+D x) -
      (L+E+Q+1+Real.log 2-2*Real.log ((p-a)/2)-2*Real.log ((1-a)/2)) - 1 ≤ H := by
  let d := p-a
  let s := a-b
  let α := 1-b
  let β := (p-b)/α
  let C := L+E+Q+1+Real.log 2-2*Real.log (d/2)-2*Real.log ((1-a)/2)
  have hd : 0 < d := by dsimp [d]; linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hβ0 : 0 < β := div_pos hr hα0
  have hβlog := Real.log_le_log (show 0 < d/2 by positivity) hβ
  have hαlog := Real.log_le_log (show 0 < (1-a)/2 by linarith) hα
  have hdlog : Real.log (d/2) ≤ 0 := Real.log_nonpos (by positivity) (by dsimp [d]; linarith)
  have halog : Real.log ((1-a)/2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; linarith [Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  rw [ell_identity x (a-b) (1-b) hx hα0] at hRatio
  have hB : x+D x-2*Real.log (1+x*max s 0)-C ≤
      Real.log (N/4)/k+2*Real.log β+Real.log k-1-
        (k-1)/2*(p/(2*(p-b)*k₀))-Real.log 2 := by
    change Real.log (d/2) ≤ Real.log β at hβlog
    change Real.log ((1-a)/2) ≤ Real.log α at hαlog
    dsimp [D,C,s,α,β,d] at *
    linarith
  have h13 := (mul_le_mul_of_nonneg_left hB hr.le).trans hfinite
  have hrs : d+s = p-b := by dsimp [d,s]; ring
  rw [← hrs] at h13
  have hfinish := deficit_finish p d s x C H (by linarith) hp hd (by rw [hrs]; exact hr.le)
    (by rw [hrs]; linarith) hx hlx hC (by dsimp [s]; linarith) h13
  exact hfinish


/-- Uniform deficit estimate from the entropy cutoff and the single
logarithmic k0 estimate. No upper estimate on s or r is assumed. -/
theorem near_minimum_deficit_bound (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hsort : Antitone w)
    (p a x B : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) (hs : HasSum w p)
    (he : Summable (fun i => -(w i * Real.log (w i/p))))
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (hB : 0 ≤ B) (hlx : 1 ≤ Real.log x)
    (hk₀log : x-Real.log (Real.log x)-B ≤ Real.log (k₀:ℝ))
    (hcut : hweight w p ≤ (p-a)*x+(2*(p-a)+1)*Real.log x) :
    (a-head w k₀)*x ≤ 4*Real.log x+B := by
  let b := head w k₀
  let r := p-b
  have hhead : 0 ≤ b := Finset.sum_nonneg fun i _ => hw i
  have hhead' : b ≤ p := by
    dsimp [b, head]
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => hw j)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hlo := SpectralEntropy.Phase.tail_entropy_bound w hw hsort p (by linarith) hs he k₀ hk₀
  change r * Real.log (k₀:ℝ) ≤ hweight w p at hlo
  have h' := mul_le_mul_of_nonneg_left hk₀log hr0
  have hlpos : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlx
  have hlupper := Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith)
  have hm := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ Real.log (Real.log x)+B by linarith)
  have hcoef := mul_le_mul_of_nonneg_right (show 2*(p-a)+1 ≤ 3 by linarith) (show 0 ≤ Real.log x by linarith)
  change (a-b)*x ≤ _
  dsimp [r] at *
  nlinarith

/-- A fully explicit sufficient large-x criterion for ell ≥ (ln x)/2
using the previous deficit bound and a positive lower bound on α. -/
theorem ell_half_log (x s α α₀ B : ℝ) (hx : 1 ≤ x)
    (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hα1 : α ≤ 1)
    (hB : 0 ≤ B) (hs : s*x ≤ 4*Real.log x+B)
    (hlarge : (17+B)/α₀ ≤ Real.sqrt (Real.sqrt x)) :
    Real.log x/2 ≤ Real.log (1 / ((max s 0+1/x)/α)) ∧
    Real.log (1 / ((max s 0+1/x)/α)) ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hαpos : 0 < α := hα₀.trans_le hα
  let t := Real.sqrt (Real.sqrt x)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by
    apply (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr
    apply (Real.le_sqrt (by norm_num) hx0.le).mpr
    norm_num
    exact hx
  have ht2 : t^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlogt : Real.log t = Real.log x/4 := by
    dsimp [t]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0.le]
    ring
  have hlogx : Real.log x ≤ 4*t := by
    linarith [Real.log_le_sub_one_of_pos ht]
  have hspos : x*max s 0 ≤ 4*Real.log x+B := by
    rcases le_total s 0 with h | h
    · rw [max_eq_right h]
      linarith [Real.log_nonneg hx]
    · rw [max_eq_left h]
      linarith [mul_comm x s]
  have hlarge' := (div_le_iff₀ hα₀).mp hlarge
  have hprod := mul_le_mul_of_nonneg_right hlarge' ht.le
  have h1 : 1+x*max s 0 ≤ α*Real.sqrt x := by
    have h2 := mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg x)
    have hBt := mul_le_mul_of_nonneg_left ht1 hB
    nlinarith [ht2]
  have hpos : 0 < 1+x*max s 0 := by positivity
  have hlog := Real.log_le_log hpos h1
  rw [Real.log_mul hαpos.ne' (Real.sqrt_pos.2 hx0).ne', Real.log_sqrt hx0.le] at hlog
  rw [ell_identity x s α hx0 hαpos]
  have hlnα := Real.log_nonpos hαpos.le hα1
  have hln := Real.log_nonneg (show 1 ≤ 1+x*max s 0 by linarith [mul_nonneg hx0.le (le_max_right s 0)])
  constructor <;> linarith


#print axioms tail_mass
#print axioms tail_normalization
#print axioms tail_rescale
#print axioms doubled_mass
#print axioms doubled_entropy
#print axioms doubled_qmax
#print axioms atomic_mass
#print axioms atomic_integral
#print axioms cos_integrable
#print axioms scaled_cos_summable
#print axioms doubled_phase_rep
#print axioms residual_parameters
#print axioms gram_exponent_scale
#print axioms residual_mass
#print axioms moment_split
#print axioms residual_gram_mix
#print axioms log_factorial_lower
#print axioms linked_finite_lower
#print axioms ell_identity
#print axioms deficit_floor
#print axioms D_bounds
#print axioms deficit_finish
#print axioms cutoff_excluded
#print axioms asymptotic_scalar_reduction
#print axioms near_minimum_deficit_bound
#print axioms ell_half_log

end
end SpectralEntropy.Composition
