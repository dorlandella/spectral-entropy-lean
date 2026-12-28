module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic

@[expose] public section

/-!  Lemma 6 formalization: entropy and collision estimates. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ComplexConjugate
open Filter Finset Topology
namespace SpectralEntropy.Count

noncomputable section

/-- Shannon entropy in nats for a summable entropy integrand. -/
def entropy {ι : Type*} (p : ι → ℝ) : ℝ := ∑' i, -(p i * Real.log (p i))

/-- Collision probability. -/
def collision {ι : Type*} (p : ι → ℝ) : ℝ := ∑' i, p i ^ 2

theorem prob_le_one {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (i : ι) : p i ≤ 1 := by
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum i (fun j _ => hp j)

theorem collision_summable {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) : Summable (fun i => p i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hs.summable
  nlinarith [mul_nonneg (hp i) (sub_nonneg.mpr (prob_le_one p hp hs i))]

theorem collision_pos {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) : 0 < collision p := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    have hzero : p = 0 := funext h
    rw [hzero] at hs
    simpa using hs.tsum_eq
  have hle := (collision_summable p hp hs).le_tsum i (fun j _ => sq_nonneg (p j))
  exact (sq_pos_of_ne_zero hi).trans_le hle

/-- Countable Shannon-to-collision (Rényi-2) entropy inequality.
The proof is the scalar tangent bound log x ≤ x-1, summed with explicit
summability; zero-probability labels are allowed. -/
theorem entropy_ge_neg_log_collision {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hent : Summable (fun i => -(p i * Real.log (p i)))) :
    -Real.log (collision p) ≤ entropy p := by
  let S := collision p
  have hS : 0 < S := collision_pos p hp hs
  have hpt (i : ι) : p i * Real.log (p i) ≤
      p i * Real.log S + (p i ^ 2 / S - p i) := by
    by_cases hz : p i = 0
    · simp [hz]
    have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
    have h := Real.log_le_sub_one_of_pos (div_pos hpi hS)
    rw [Real.log_div hz hS.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h (hp i)
    have hid : p i * (p i / S - 1) = p i ^ 2 / S - p i := by ring
    rw [hid] at hmul
    linarith
  have hL : Summable (fun i => p i * Real.log (p i)) := by
    simpa using hent.neg
  have hA : Summable (fun i => p i * Real.log S) := hs.summable.mul_right _
  have hB : Summable (fun i => p i ^ 2 / S) := (collision_summable p hp hs).div_const _
  have hRt := hA.add (hB.sub hs.summable)
  have h := hL.tsum_le_tsum hpt hRt
  rw [hA.tsum_add (hB.sub hs.summable), hB.tsum_sub hs.summable,
    tsum_mul_right, tsum_div_const, hs.tsum_eq] at h
  change (∑' i, p i * Real.log (p i)) ≤ 1 * Real.log S + (S / S - 1) at h
  rw [div_self hS.ne'] at h
  simp only [entropy, tsum_neg]
  change -Real.log S ≤ -(∑' i, p i * Real.log (p i))
  linarith

/-- The per-count factorial estimate used by the weighted-count argument. -/
theorem log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (n.succ : ℝ) by positivity)
    push_cast at *
    linarith

/-- A countable collision probability is bounded by any uniform upper bound
on its individual probabilities. -/
theorem collision_le_cap {ι : Type*} (p : ι → ℝ) (M : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (hcap : ∀ i, p i ≤ M) :
    collision p ≤ M := by
  have h := (collision_summable p hp hs).tsum_le_tsum
    (fun i => show p i ^ 2 ≤ M * p i by nlinarith [mul_nonneg (hp i) (sub_nonneg.mpr (hcap i))])
    (hs.summable.mul_left M)
  simpa [collision, tsum_mul_left, hs.tsum_eq] using h

/-- Convert the collision bound furnished by the Gram argument to the lower
bound on count entropy. This applies to finite and countable distributions. -/
theorem count_entropy_lower {ι : Type*} (P : ι → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (hent : Summable (fun i => -(P i * Real.log (P i))))
    (N k : ℕ) (hN : 0 < N) (β : ℝ) (hβ : 0 < β)
    (hcol : collision P ≤ 4 / ((N : ℝ) * β^(2*k))) :
    Real.log ((N : ℝ)/4) + 2*(k : ℝ)*Real.log β ≤ entropy P := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpos := collision_pos P hp hs
  have hl := Real.log_le_log hpos hcol
  rw [Real.log_div (by norm_num) (by positivity),
    Real.log_mul hN'.ne' (by positivity), Real.log_pow] at hl
  rw [Real.log_div hN'.ne' (by norm_num)]
  push_cast at hl
  have he := entropy_ge_neg_log_collision P hp hs hent
  linarith

/-- Last algebraic step of Lemma 6. The count-distribution identity and
factorial expectation estimate are explicit input hypotheses here. -/
theorem weighted_bound_from_count {ι κ : Type*} (q : ι → ℝ) (P : κ → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (hent : Summable (fun i => -(P i * Real.log (P i))))
    (N k : ℕ) (hN : 0 < N) (hk : 0 < k)
    (β qmax F : ℝ) (hβ : 0 < β)
    (hcol : collision P ≤ 4 / ((N : ℝ) * β^(2*k)))
    (hid : entropy P = (k : ℝ)*entropy q - Real.log (k.factorial : ℝ) + F)
    (hF : F ≤ (k : ℝ)*((k : ℝ)-1)/2*qmax) :
    Real.log ((N : ℝ)/4)/(k : ℝ) + 2*Real.log β +
      Real.log (k.factorial : ℝ)/(k : ℝ) - ((k : ℝ)-1)/2*qmax ≤ entropy q := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := count_entropy_lower P hp hs hent N k hN β hβ hcol
  rw [hid] at h
  apply le_of_mul_le_mul_left ?_ hk'
  rw [show (k : ℝ)*(Real.log ((N : ℝ)/4)/(k : ℝ) + 2*Real.log β +
      Real.log (k.factorial : ℝ)/(k : ℝ) - ((k : ℝ)-1)/2*qmax) =
      Real.log ((N : ℝ)/4) + 2*(k : ℝ)*Real.log β +
       Real.log (k.factorial : ℝ) - (k : ℝ)*((k : ℝ)-1)/2*qmax by
        field_simp]
  linarith

/-- Finite Gram energy identity, rearranging absolutely finite sums. -/
theorem finite_gram_energy_eq {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (P : κ → ℝ) (v : ι → κ → ℂ) :
    (∑ i, ∑ j, Complex.normSq (∑ r ∈ s, (P r : ℂ) * conj (v i r) * v j r)) =
      ∑ r ∈ s, ∑ t ∈ s, P r * P t * Complex.normSq (∑ i, conj (v i r) * v i t) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  simp_rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := s)]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Retaining diagonal terms bounds a finite partial Gram energy from below.
The probability mass need not sum to one on the finite partial support. -/
theorem finite_gram_collision {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (P : κ → ℝ) (v : ι → κ → ℂ)
    (hp : ∀ r, 0 ≤ P r) (hv : ∀ i r, Complex.normSq (v i r) = 1) :
    (Fintype.card ι : ℝ)^2 * (∑ r ∈ s, P r^2) ≤
      ∑ i, ∑ j, Complex.normSq (∑ r ∈ s, (P r : ℂ) * conj (v i r) * v j r) := by
  rw [finite_gram_energy_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hdiag : (∑ i, conj (v i r) * v i r) = (Fintype.card ι : ℂ) := by
    simp_rw [← Complex.normSq_eq_conj_mul_self, hv, Complex.ofReal_one]
    simp
  have h := Finset.single_le_sum
    (f := fun t => P r * P t * Complex.normSq (∑ i, conj (v i r) * v i t))
    (fun t _ => mul_nonneg (mul_nonneg (hp r) (hp t)) (Complex.normSq_nonneg _)) hr
  rw [hdiag, Complex.normSq_natCast] at h
  nlinarith

/-- Countable-support extension of the Gram collision bound. The net over
finite subsets is used, so no summation-order assumption is needed. -/
theorem countable_gram_collision {ι κ : Type*} [Fintype ι]
    (P : κ → ℝ) (v : ι → κ → ℂ)
    (hp : ∀ r, 0 ≤ P r) (hs : HasSum P 1)
    (hv : ∀ i r, Complex.normSq (v i r) = 1) :
    (Fintype.card ι : ℝ)^2 * collision P ≤
      ∑ i, ∑ j, Complex.normSq (∑' r, (P r : ℂ) * conj (v i r) * v j r) := by
  have hnorm (i : ι) (r : κ) : ‖v i r‖ = 1 := by
    have h := hv i r
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i r)]
  have hT (i j : ι) : Summable (fun r => (P r : ℂ) * conj (v i r) * v j r) := by
    apply Summable.of_norm_bounded hs.summable
    intro r
    simp [hnorm, abs_of_nonneg (hp r)]
  have hlim (i j : ι) :
      Tendsto (fun s : Finset κ => ∑ r ∈ s, (P r : ℂ) * conj (v i r) * v j r)
        atTop (𝓝 (∑' r, (P r : ℂ) * conj (v i r) * v j r)) :=
    (hT i j).hasSum
  have hE : Tendsto
      (fun s : Finset κ => ∑ i, ∑ j, Complex.normSq (∑ r ∈ s, (P r : ℂ) * conj (v i r) * v j r))
      atTop (𝓝 (∑ i, ∑ j, Complex.normSq (∑' r, (P r : ℂ) * conj (v i r) * v j r))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact Complex.continuous_normSq.continuousAt.tendsto.comp (hlim i j)
  have hC : Tendsto
      (fun s : Finset κ => (Fintype.card ι : ℝ)^2 * ∑ r ∈ s, P r^2)
      atTop (𝓝 ((Fintype.card ι : ℝ)^2 * collision P)) :=
    tendsto_const_nhds.mul (collision_summable P hp hs).hasSum
  exact le_of_tendsto_of_tendsto hC hE (Eventually.of_forall fun s => finite_gram_collision s P v hp hv)

/-- With the powered Gram representation and the inequality of Lemma 5,
the count-distribution collision bound required in Lemma 6 follows. -/
theorem powered_gram_collision {κ : Type*} {N k : ℕ}
    (hN : 0 < N) (P : κ → ℝ) (v : Fin N → κ → ℂ)
    (hp : ∀ r, 0 ≤ P r) (hs : HasSum P 1)
    (hv : ∀ i r, Complex.normSq (v i r) = 1)
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (hβ : 0 < β)
    (hrep : ∀ i j, (A i j : ℂ)^k = ∑' r, (P r : ℂ)*conj (v i r)*v j r)
    (hmix : β^(2*k)*(∑ i, ∑ j, A i j^(2*k)) ≤ 4*(N : ℝ)) :
    collision P ≤ 4/((N : ℝ)*β^(2*k)) := by
  have h := countable_gram_collision P v hp hs hv
  simp only [Fintype.card_fin, ← hrep, map_pow, Complex.normSq_ofReal] at h
  simp_rw [← pow_two, ← pow_mul] at h
  have hpN : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : 0 < β^(2*k) := pow_pos hβ _
  rw [le_div_iff₀ (mul_pos hpN hb)]
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hb)
  have h2 := h1.trans hmix
  apply le_of_mul_le_mul_left ?_ hpN
  convert h2 using 1 <;> ring

/-- Every finite family of count vectors is supported in a common
finite subset of labels. -/
theorem sym_cover {κ : Type*} [DecidableEq κ] (k : ℕ)
    (s : Finset (Sym κ k)) : ∃ t : Finset κ, s ⊆ t.sym k := by
  refine ⟨s.biUnion (fun r => r.val.toFinset), ?_⟩
  intro r hr
  rw [Finset.mem_sym_iff]
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨r, hr, by simpa using ha⟩

/-- The count-vector exhaustion is cofinal for any label type. -/
theorem sym_tendsto {κ : Type*} [DecidableEq κ] (k : ℕ) :
    Tendsto (fun t : Finset κ => t.sym k) atTop atTop := by
  exact tendsto_atTop_atTop_of_monotone (fun _ _ h => Finset.sym_mono h k) (sym_cover k)

/-- Multinomial mass of a count vector represented as a multiset of size k. -/
def countMass {κ : Type*} [DecidableEq κ] {k : ℕ} (q : κ → ℝ)
    (r : Sym κ k) : ℝ := (r.val.countPerms : ℝ) * (r.val.map q).prod

theorem countMass_nonneg {κ : Type*} [DecidableEq κ] {k : ℕ}
    (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a) (r : Sym κ k) :
    0 ≤ countMass q r := by
  apply mul_nonneg (by positivity)
  apply Multiset.prod_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hq a

/-- The multinomial count distribution is normalized even for countably
infinite support. Finite-subset multinomial expansions and cofinality
justify the infinite sum. -/
theorem countMass_hasSum {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ) :
    HasSum (fun r : Sym κ k => countMass q r) 1 := by
  have hbound (s : Finset (Sym κ k)) : ∑ r ∈ s, countMass q r ≤ 1 := by
    obtain ⟨t, ht⟩ := sym_cover k s
    calc
      _ ≤ ∑ r ∈ t.sym k, countMass q r :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun r _ _ => countMass_nonneg q hq r)
      _ = (∑ a ∈ t, q a)^k := (Finset.sum_pow q k).symm
      _ ≤ 1 := pow_le_one₀ (Finset.sum_nonneg (fun a _ => hq a))
        (by rw [← hs.tsum_eq]; exact hs.summable.sum_le_tsum t (fun a _ => hq a))
  have hsu : Summable (fun r : Sym κ k => countMass q r) :=
    summable_of_sum_le (countMass_nonneg q hq) hbound
  have hfin : ∀ t : Finset κ,
      ∑ r ∈ t.sym k, countMass q r = (∑ a ∈ t, q a)^k :=
    fun t => (Finset.sum_pow q k).symm
  have h1 : Tendsto (fun t : Finset κ => ∑ r ∈ t.sym k, countMass q r)
      atTop (𝓝 (∑' r : Sym κ k, countMass q r)) := hsu.hasSum.comp (sym_tendsto k)
  have h2 : Tendsto (fun t : Finset κ => (∑ a ∈ t, q a)^k) atTop (𝓝 ((1 : ℝ)^k)) :=
    hs.pow k
  simp_rw [hfin] at h1
  have he := tendsto_nhds_unique h1 h2
  rw [one_pow] at he
  rw [← he]
  exact hsu.hasSum

/-- Product of unit phases for a count vector. -/
def countPhase {ι κ : Type*} {k : ℕ} (u : ι → κ → ℂ)
    (i : ι) (r : Sym κ k) : ℂ := (r.val.map (u i)).prod

theorem countPhase_unit {ι κ : Type*} {k : ℕ} (u : ι → κ → ℂ)
    (hu : ∀ i a, Complex.normSq (u i a) = 1) (i : ι) (r : Sym κ k) :
    Complex.normSq (countPhase u i r) = 1 := by
  simp [countPhase, map_multiset_prod, Multiset.map_map, hu]

/-- Pointwise product expansion for the multinomial term. -/
theorem countTerm_eq {ι κ : Type*} [DecidableEq κ] {k : ℕ}
    (q : κ → ℝ) (u : ι → κ → ℂ) (i j : ι) (r : Sym κ k) :
    (r.val.countPerms : ℂ) *
      (r.val.map (fun a => (q a : ℂ)*conj (u i a)*u j a)).prod =
    (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r := by
  have hcast : ((r.val.map q).prod : ℂ) =
      (r.val.map fun a => (q a : ℂ)).prod := by
    simpa [Multiset.map_map] using map_multiset_prod Complex.ofRealHom (r.val.map q)
  simp [countMass, countPhase, Multiset.prod_map_mul, map_multiset_prod,
    Multiset.map_map, Complex.ofReal_natCast, mul_assoc]
  exact Or.inl (Or.inl hcast.symm)

/-- Countable multinomial power identity for a weighted complex Gram entry.
The phase representation admits every unit complex phase, including all
the exponential phases in the manuscript. -/
theorem countable_multinomial_power {ι κ : Type*} [DecidableEq κ]
    (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (u : ι → κ → ℂ) (hu : ∀ i a, Complex.normSq (u i a) = 1)
    (k : ℕ) (i j : ι) :
    (∑' a, (q a : ℂ)*conj (u i a)*u j a)^k =
      ∑' r : Sym κ k, (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r := by
  have unorm (i : ι) (a : κ) : ‖u i a‖ = 1 := by
    have h := hu i a
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (u i a)]
  have vpnorm (i : ι) (r : Sym κ k) : ‖countPhase u i r‖ = 1 := by
    have h := countPhase_unit u hu i r
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (countPhase u i r)]
  have hqsu : Summable (fun a => (q a : ℂ)*conj (u i a)*u j a) := by
    apply Summable.of_norm_bounded hs.summable
    intro a
    simp [unorm, abs_of_nonneg (hq a)]
  have hP := countMass_hasSum q hq hs k
  have hPsu : Summable (fun r : Sym κ k =>
      (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r) := by
    apply Summable.of_norm_bounded hP.summable
    intro r
    simp [vpnorm, abs_of_nonneg (countMass_nonneg q hq r)]
  have h1 : Tendsto (fun t : Finset κ => (∑ a ∈ t, (q a : ℂ)*conj (u i a)*u j a)^k)
      atTop (𝓝 ((∑' a, (q a : ℂ)*conj (u i a)*u j a)^k)) := hqsu.hasSum.pow k
  have h2 : Tendsto (fun t : Finset κ =>
      ∑ r ∈ t.sym k, (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r)
      atTop (𝓝 (∑' r : Sym κ k, (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r)) :=
    hPsu.hasSum.comp (sym_tendsto k)
  have hfin (t : Finset κ) :
      (∑ a ∈ t, (q a : ℂ)*conj (u i a)*u j a)^k =
      ∑ r ∈ t.sym k, (countMass q r : ℂ)*conj (countPhase u i r)*countPhase u j r := by
    rw [Finset.sum_pow]
    exact Finset.sum_congr rfl (fun r _ => countTerm_eq q u i j r)
  simp_rw [hfin] at h1
  exact tendsto_nhds_unique h1 h2

/-- The actual count distribution satisfies the collision ceiling from
Lemma 5, with no auxiliary normalization or power-expansion hypothesis. -/
theorem countMass_gram_collision {κ : Type*} [DecidableEq κ] {N k : ℕ}
    (hN : 0 < N) (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (u : Fin N → κ → ℂ) (hu : ∀ i a, Complex.normSq (u i a) = 1)
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (hβ : 0 < β)
    (hrep : ∀ i j, (A i j : ℂ) = ∑' a, (q a : ℂ)*conj (u i a)*u j a)
    (hmix : β^(2*k)*(∑ i, ∑ j, A i j^(2*k)) ≤ 4*(N : ℝ)) :
    collision (fun r : Sym κ k => countMass q r) ≤ 4/((N : ℝ)*β^(2*k)) := by
  apply powered_gram_collision hN (fun r : Sym κ k => countMass q r)
    (countPhase u) (countMass_nonneg q hq) (countMass_hasSum q hq hs k)
    (countPhase_unit u hu) A β hβ ?_ hmix
  intro i j
  rw [hrep]
  exact countable_multinomial_power q hq hs u hu k i j

/-- Multinomial recurrence upon adding one label. -/
theorem countPerms_cons_mul {κ : Type*} [DecidableEq κ] (a : κ) (r : Multiset κ) :
    (a ::ₘ r).countPerms * (a ::ₘ r).count a = (r.card + 1) * r.countPerms := by
  rw [Multiset.countPerms_filter_ne a (a ::ₘ r), Multiset.countPerms_filter_ne a r]
  simp only [Multiset.card_cons, Multiset.count_cons_self, Multiset.filter_cons]
  rw [ite_eq_right (show ¬ a ≠ a from fun h => h rfl), zero_add]
  rw [← Nat.mul_assoc, Nat.add_one_mul_choose_eq]
  ac_rfl

/-- Weighted count recurrence; no positivity of individual q labels required. -/
theorem countMass_cons_mul {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (a : κ) {k : ℕ} (r : Sym κ k) :
    countMass q (a ::ₛ r) * ((a ::ₛ r).val.count a : ℝ) =
      (k+1 : ℝ) * q a * countMass q r := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (countPerms_cons_mul a r.val)
  push_cast at h
  have hcard : r.val.card = k := r.property
  rw [hcard] at h
  change ((a ::ₘ r.val).countPerms : ℝ) * ((a ::ₘ r.val).map q).prod *
      ((a ::ₘ r.val).count a : ℝ) =
        (↑k + 1) * q a * ((r.val.countPerms : ℝ) * (r.val.map q).prod)
  simp only [Multiset.map_cons, Multiset.prod_cons]
  linear_combination q a * (r.val.map q).prod * h

/-- Adding a fixed label is a bijection from size k count vectors to those
size k+1 count vectors containing that label. -/
def consEquiv {κ : Type*} [DecidableEq κ] (a : κ) (k : ℕ) :
    Sym κ k ≃ {r : Sym κ (k+1) // a ∈ r} where
  toFun r := ⟨a ::ₛ r, Sym.mem_cons_self a r⟩
  invFun r := r.val.erase a r.property
  left_inv r := Sym.erase_cons_head r a
  right_inv r := Subtype.ext (Sym.cons_erase r.property)

/-- Summing a function that vanishes on count vectors not containing a
is equivalent to summing over count vectors with one copy of a removed. -/
theorem tsum_cons {κ : Type*} [DecidableEq κ] (a : κ) (k : ℕ)
    (f : Sym κ (k+1) → ℝ) (hf : ∀ r, a ∉ r → f r = 0) :
    (∑' r, f r) = ∑' r : Sym κ k, f (a ::ₛ r) := by
  have hsub : (∑' r, f r) = ∑' r : {r : Sym κ (k+1) // a ∈ r}, f r := by
    calc
      _ = ∑' r, Set.indicator {r : Sym κ (k+1) | a ∈ r} f r := by
        apply tsum_congr
        intro r
        by_cases h : a ∈ r
        · simp [h]
        · simp [h, hf r h]
      _ = _ := (_root_.tsum_subtype {r : Sym κ (k+1) | a ∈ r} f).symm
  rw [hsub]
  exact ((consEquiv a k).tsum_eq (fun r => f r.val)).symm

/-- First marginal count moment, including countably many labels. -/
theorem countMass_first_moment {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ) (a : κ) :
    (∑' r : Sym κ k, countMass q r * (r.val.count a : ℝ)) = (k : ℝ)*q a := by
  cases k with
  | zero =>
    have hz (r : Sym κ 0) : r.val.count a = 0 := by
      have h := Multiset.count_le_card a r.val
      rw [r.property] at h
      omega
    simp_rw [hz, Nat.cast_zero, mul_zero]
    simp
  | succ k =>
    rw [tsum_cons a k _ (fun r hr => by
      rw [Multiset.count_eq_zero_of_notMem hr]; simp)]
    simp_rw [countMass_cons_mul]
    rw [tsum_mul_left, (countMass_hasSum q hq hs k).tsum_eq, mul_one]
    push_cast
    rfl

/-- Second falling-factorial moment, including countably many labels. -/
theorem countMass_second_moment {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ) (a : κ) :
    (∑' r : Sym κ k, countMass q r * (r.val.count a : ℝ)*((r.val.count a : ℝ)-1)) =
      (k : ℝ)*((k : ℝ)-1)*q a^2 := by
  cases k with
  | zero =>
    have hz (r : Sym κ 0) : r.val.count a = 0 := by
      have h := Multiset.count_le_card a r.val
      rw [r.property] at h
      omega
    simp_rw [hz, Nat.cast_zero, mul_zero]
    simp
  | succ k =>
    rw [tsum_cons a k _ (fun r hr => by
      rw [Multiset.count_eq_zero_of_notMem hr]; simp)]
    simp_rw [countMass_cons_mul]
    have hcount (r : Sym κ k) :
        (((a ::ₛ r).val.count a : ℝ)-1) = (r.val.count a : ℝ) := by
      change (((a ::ₘ r.val).count a : ℝ)-1) = _
      simp
    simp_rw [hcount, mul_assoc]
    rw [tsum_mul_left, tsum_mul_left, countMass_first_moment q hq hs k a]
    push_cast
    ring

/-- Nonnegative Tonelli interchange for functions supported on the labels
of each count vector. Summability of the label-marginal sums is explicit. -/
theorem count_tonelli {κ : Type*} [DecidableEq κ] {k : ℕ}
    (f : κ → Sym κ k → ℝ) (hf : ∀ a r, 0 ≤ f a r)
    (hfzero : ∀ a r, a ∉ r → f a r = 0)
    (hs : ∀ a, Summable (f a))
    (ht : Summable fun a => ∑' r, f a r) :
    Summable (fun r : Sym κ k => ∑ a ∈ r.val.toFinset, f a r) ∧
      (∑' r : Sym κ k, ∑ a ∈ r.val.toFinset, f a r) = ∑' a, ∑' r, f a r := by
  have hprod : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun ar => hf ar.1 ar.2)).mpr ⟨hs, ht⟩
  have hrev : Summable (fun ra : Sym κ k × κ => f ra.2 ra.1) :=
    (Equiv.prodComm (Sym κ k) κ).summable_iff.mpr hprod
  have hsRow := ((summable_prod_of_nonneg
    (show 0 ≤ (fun ra : Sym κ k × κ => f ra.2 ra.1) from fun ra => hf ra.2 ra.1)).mp hrev).2
  have hrow (r : Sym κ k) : (∑' a, f a r) = ∑ a ∈ r.val.toFinset, f a r :=
    tsum_eq_sum (fun a ha => hfzero a r (fun hm => ha (Multiset.mem_toFinset.mpr hm)))
  simp_rw [hrow] at hsRow
  refine ⟨hsRow, ?_⟩
  have hcomm := hprod.tsum_comm
  simp_rw [hrow] at hcomm
  exact hcomm

/-- Weighted expected label sum using the first marginal moment.
The label entropy need not be bounded, only summable with q. -/
theorem countMass_weighted_first {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ)
    (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a) (hqw : Summable fun a => q a * w a) :
    Summable (fun r : Sym κ k => countMass q r *
      (∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*w a)) ∧
    (∑' r : Sym κ k, countMass q r *
      (∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*w a)) =
      (k : ℝ)*(∑' a, q a*w a) := by
  have hP := countMass_hasSum q hq hs k
  have hnonneg (a : κ) (r : Sym κ k) :
      0 ≤ countMass q r * (r.val.count a : ℝ)*w a :=
    mul_nonneg (mul_nonneg (countMass_nonneg q hq r) (by positivity)) (hw a)
  have hl (a : κ) : Summable (fun r : Sym κ k => countMass q r * (r.val.count a : ℝ)*w a) := by
    apply Summable.of_nonneg_of_le (hnonneg a) ?_ (hP.summable.mul_right ((k : ℝ)*w a))
    intro r
    have hcount : (r.val.count a : ℝ) ≤ k := by
      exact_mod_cast (Multiset.count_le_card a r.val).trans_eq r.property
    calc
      _ ≤ countMass q r * (k : ℝ)*w a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcount (countMass_nonneg q hq r)) (hw a)
      _ = _ := by ring
  have hc (a : κ) :
      (∑' r : Sym κ k, countMass q r * (r.val.count a : ℝ)*w a) = (k : ℝ)*(q a*w a) := by
    rw [tsum_mul_right, countMass_first_moment q hq hs k a]
    ring
  have h := count_tonelli (fun a (r : Sym κ k) => countMass q r * (r.val.count a : ℝ)*w a)
    hnonneg (fun a r hr => by rw [Multiset.count_eq_zero_of_notMem hr]; simp) hl (by
      simp_rw [hc]; exact hqw.mul_left _)
  have he (r : Sym κ k) :
      (∑ a ∈ r.val.toFinset, countMass q r * (r.val.count a : ℝ)*w a) =
      countMass q r*(∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*w a) := by
    simp_rw [mul_assoc, Finset.mul_sum]
  simp_rw [he, hc, tsum_mul_left] at h
  exact h

/-- Ordered-pair count expectation summed over all labels. -/
theorem countMass_total_second {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ) :
    Summable (fun r : Sym κ k => countMass q r *
      (∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*((r.val.count a : ℝ)-1))) ∧
    (∑' r : Sym κ k, countMass q r *
      (∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*((r.val.count a : ℝ)-1))) =
      (k : ℝ)*((k : ℝ)-1)*collision q := by
  have hP := countMass_hasSum q hq hs k
  have hnonneg (a : κ) (r : Sym κ k) :
      0 ≤ countMass q r * (r.val.count a : ℝ)*((r.val.count a : ℝ)-1) := by
    by_cases hz : r.val.count a = 0
    · rw [hz]; norm_num
    · have h1 : (1 : ℝ) ≤ r.val.count a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      exact mul_nonneg (mul_nonneg (countMass_nonneg q hq r) (by positivity)) (sub_nonneg.mpr h1)
  have hl (a : κ) : Summable (fun r : Sym κ k =>
      countMass q r * (r.val.count a : ℝ)*((r.val.count a : ℝ)-1)) := by
    apply Summable.of_nonneg_of_le (hnonneg a) ?_ (hP.summable.mul_right ((k : ℝ)^2))
    intro r
    have hcount : (r.val.count a : ℝ) ≤ k := by
      exact_mod_cast (Multiset.count_le_card a r.val).trans_eq r.property
    have hle : (r.val.count a : ℝ)*((r.val.count a : ℝ)-1) ≤ (k : ℝ)^2 := by
      have hsquare := pow_le_pow_left₀ (show 0 ≤ (r.val.count a : ℝ) by positivity) hcount 2
      nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (countMass_nonneg q hq r)
  have h := count_tonelli (fun a (r : Sym κ k) =>
      countMass q r * (r.val.count a : ℝ)*((r.val.count a : ℝ)-1))
    hnonneg (fun a r hr => by rw [Multiset.count_eq_zero_of_notMem hr]; simp) hl (by
      simp_rw [countMass_second_moment q hq hs k]; exact (collision_summable q hq hs).mul_left _)
  have he (r : Sym κ k) :
      (∑ a ∈ r.val.toFinset, countMass q r * (r.val.count a : ℝ)*((r.val.count a : ℝ)-1)) =
      countMass q r*(∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*((r.val.count a : ℝ)-1)) := by
    simp_rw [mul_assoc, Finset.mul_sum]
  simp_rw [he, countMass_second_moment q hq hs k, tsum_mul_left] at h
  exact h

/-- Sum of logarithms of count factorials for one count vector. -/
def logFactorialSum {κ : Type*} [DecidableEq κ] {k : ℕ} (r : Sym κ k) : ℝ :=
  ∑ a ∈ r.val.toFinset, Real.log ((r.val.count a).factorial : ℝ)

theorem logFactorialSum_nonneg {κ : Type*} [DecidableEq κ] {k : ℕ} (r : Sym κ k) :
    0 ≤ logFactorialSum r := by
  apply Finset.sum_nonneg
  intro a _
  apply Real.log_nonneg
  exact_mod_cast Nat.factorial_pos (r.val.count a)

/-- Factorial expectation bound of Lemma 6, including its summability. -/
theorem factorial_expectation {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1) (k : ℕ) (hk : 0 < k)
    (qmax : ℝ) (hcap : ∀ a, q a ≤ qmax) :
    Summable (fun r : Sym κ k => countMass q r * logFactorialSum r) ∧
    (∑' r : Sym κ k, countMass q r * logFactorialSum r) ≤
      (k : ℝ)*((k : ℝ)-1)/2*qmax := by
  have hpair := countMass_total_second q hq hs k
  have hpoint (r : Sym κ k) :
      countMass q r * logFactorialSum r ≤
      (countMass q r*(∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*((r.val.count a : ℝ)-1)))/2 := by
    have h := Finset.sum_le_sum (s := r.val.toFinset)
      (fun a _ => log_factorial_le (r.val.count a))
    rw [← Finset.sum_div] at h
    have hh := mul_le_mul_of_nonneg_left h (countMass_nonneg q hq r)
    unfold logFactorialSum
    convert hh using 1; ring
  have hS : Summable (fun r : Sym κ k => countMass q r * logFactorialSum r) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (countMass_nonneg q hq r)
      (logFactorialSum_nonneg r)) hpoint (hpair.1.div_const 2)
  refine ⟨hS, ?_⟩
  have h := hS.tsum_le_tsum hpoint (hpair.1.div_const 2)
  rw [tsum_div_const, hpair.2] at h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcoef : 0 ≤ (k : ℝ)*((k : ℝ)-1) := mul_nonneg (by positivity) (sub_nonneg.mpr hk1)
  have hc := mul_le_mul_of_nonneg_left (collision_le_cap q qmax hq hs hcap) hcoef
  linarith

/-- The exact multinomial factorial identity for a multiset count vector. -/
theorem countPerms_factorial_spec {κ : Type*} [DecidableEq κ] {k : ℕ}
    (r : Sym κ k) :
    (∏ a ∈ r.val.toFinset, (r.val.count a).factorial) * r.val.countPerms = k.factorial := by
  have h := Nat.multinomial_spec r.val.toFinset (fun a => r.val.count a)
  rw [Multiset.toFinset_sum_count_eq, r.property] at h
  have he : (⇑r.val.toFinsupp : κ → ℕ) = fun a => r.val.count a :=
    funext fun a => Multiset.toFinsupp_apply _ a
  rw [Multiset.countPerms, Finsupp.multinomial_eq, Multiset.toFinsupp_support, he]
  exact h

/-- Logarithm of the multinomial coefficient. -/
theorem log_countPerms {κ : Type*} [DecidableEq κ] {k : ℕ} (r : Sym κ k) :
    Real.log (r.val.countPerms : ℝ) = Real.log (k.factorial : ℝ) - logFactorialSum r := by
  have hpos : 0 < r.val.countPerms := by
    simpa [Multiset.countPerms, Finsupp.multinomial_eq] using
      Nat.multinomial_pos r.val.toFinsupp.support r.val.toFinsupp
  have h := congrArg (fun n : ℕ => Real.log (n : ℝ)) (countPerms_factorial_spec r)
  push_cast at h
  rw [Real.log_mul (by positivity) (by exact_mod_cast hpos.ne'),
    Real.log_prod (fun a _ => by positivity)] at h
  unfold logFactorialSum
  linarith

/-- The entropy identity holds pointwise even when some q labels have zero
probability. In the zero-mass case every term is zero. -/
theorem countMass_entropy_point {κ : Type*} [DecidableEq κ] {k : ℕ}
    (q : κ → ℝ) (r : Sym κ k) :
    -(countMass q r * Real.log (countMass q r)) =
      countMass q r*(∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*(-Real.log (q a))) -
      countMass q r*Real.log (k.factorial : ℝ) + countMass q r*logFactorialSum r := by
  by_cases hz : countMass q r = 0
  · rw [hz]; simp
  have hn : (r.val.countPerms : ℝ) ≠ 0 := by
    intro hn
    exact hz (by unfold countMass; rw [hn, zero_mul])
  have hprod : (r.val.map q).prod ≠ 0 := by
    intro hp
    exact hz (by unfold countMass; rw [hp, mul_zero])
  rw [Finset.prod_multiset_map_count] at hprod
  have hprodne : ∀ a ∈ r.val.toFinset, q a^(r.val.count a) ≠ 0 :=
    fun a ha => fun h => hprod (Finset.prod_eq_zero ha h)
  have hlog : Real.log (countMass q r) =
      Real.log (r.val.countPerms : ℝ) + ∑ a ∈ r.val.toFinset, (r.val.count a : ℝ)*Real.log (q a) := by
    unfold countMass
    rw [Finset.prod_multiset_map_count, Real.log_mul hn hprod, Real.log_prod hprodne]
    simp_rw [Real.log_pow]
  rw [hlog, log_countPerms]
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  ring

/-- Count entropy is finite and satisfies the manuscript's exact entropy identity.
This proves summability of the count entropy, rather than assuming it. -/
theorem countMass_entropy_identity {κ : Type*} [DecidableEq κ] (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (hent : Summable (fun a => -(q a * Real.log (q a))))
    (k : ℕ) (hk : 0 < k) (qmax : ℝ) (hcap : ∀ a, q a ≤ qmax) :
    Summable (fun r : Sym κ k => -(countMass q r * Real.log (countMass q r))) ∧
    entropy (fun r : Sym κ k => countMass q r) =
      (k : ℝ)*entropy q - Real.log (k.factorial : ℝ) +
      (∑' r : Sym κ k, countMass q r*logFactorialSum r) := by
  have hP := countMass_hasSum q hq hs k
  have h1 := countMass_weighted_first q hq hs k (fun a => -Real.log (q a))
    (fun a => neg_nonneg.mpr (Real.log_nonpos (hq a) (prob_le_one q hq hs a)))
    (by simpa only [mul_neg] using hent)
  have hF := factorial_expectation q hq hs k hk qmax hcap
  have hC := hP.summable.mul_right (Real.log (k.factorial : ℝ))
  have hS := (h1.1.sub hC).add hF.1
  have hPoint := countMass_entropy_point q (k := k)
  have hsum : Summable (fun r : Sym κ k => -(countMass q r * Real.log (countMass q r))) :=
    hS.congr (fun r => (hPoint r).symm)
  refine ⟨hsum, ?_⟩
  unfold entropy
  simp_rw [hPoint]
  rw [(h1.1.sub hC).tsum_add hF.1, h1.1.tsum_sub hC, h1.2,
    tsum_mul_right, hP.tsum_eq, one_mul]
  simp_rw [mul_neg]

/-- Lemma 6 in the unit-phase representation. All moments, normalizations,
entropy and collision bounds are proved above, including infinite support. -/
theorem weighted_count_bound {κ : Type*} [DecidableEq κ] {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (hent : Summable (fun a => -(q a * Real.log (q a))))
    (u : Fin N → κ → ℂ) (hu : ∀ i a, Complex.normSq (u i a) = 1)
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (hβ : 0 < β)
    (hrep : ∀ i j, (A i j : ℂ) = ∑' a, (q a : ℂ)*conj (u i a)*u j a)
    (hmix : β^(2*k)*(∑ i, ∑ j, A i j^(2*k)) ≤ 4*(N : ℝ)) :
    Real.log ((N : ℝ)/4)/(k : ℝ) + 2*Real.log β +
      Real.log (k.factorial : ℝ)/(k : ℝ) - ((k : ℝ)-1)/2*sSup (Set.range q) ≤ entropy q := by
  have hcap (a : κ) : q a ≤ sSup (Set.range q) :=
    le_csSup ⟨1, fun b ⟨i, hi⟩ => hi ▸ prob_le_one q hq hs i⟩ ⟨a, rfl⟩
  have hF := factorial_expectation q hq hs k hk (sSup (Set.range q)) hcap
  have hH := countMass_entropy_identity q hq hs hent k hk (sSup (Set.range q)) hcap
  have hC := countMass_gram_collision hN q hq hs u hu A β hβ hrep hmix
  exact weighted_bound_from_count q (fun r : Sym κ k => countMass q r)
    (countMass_nonneg q hq) (countMass_hasSum q hq hs k) hH.1 N k hN hk β
    (sSup (Set.range q)) _ hβ hC hH.2 hF.2

/-- Exact exponential phase representation in the printed manuscript. -/
def expPhase {ι κ : Type*} (φ : ι → κ → ℝ) (i : ι) (a : κ) : ℂ :=
  Complex.exp ((φ i a : ℂ)*Complex.I)

def spectralZ {ι κ : Type*} (q : κ → ℝ) (φ : ι → κ → ℝ)
    (i : ι) (a : κ) : ℂ := (Real.sqrt (q a) : ℂ)*expPhase φ i a

theorem expPhase_unit {ι κ : Type*} (φ : ι → κ → ℝ) (i : ι) (a : κ) :
    Complex.normSq (expPhase φ i a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, expPhase, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem spectralZ_gram_entry {ι κ : Type*} (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a)
    (φ : ι → κ → ℝ) (i j : ι) (a : κ) :
    conj (spectralZ q φ i a)*spectralZ q φ j a =
      (q a : ℂ)*conj (expPhase φ i a)*expPhase φ j a := by
  have hsq : (Real.sqrt (q a) : ℂ)^2 = (q a : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hq a)
  simp only [spectralZ, map_mul, Complex.conj_ofReal]
  calc
    _ = (Real.sqrt (q a) : ℂ)^2*conj (expPhase φ i a)*expPhase φ j a := by ring
    _ = _ := by rw [hsq]

/-- Manuscript Lemma 6, equation (9), after the bound from
Lemma 5. The complex Gram representation, natural logarithms, and
supremum of the probability masses are exactly the printed definitions. -/
theorem weighted_count_bound_phases {κ : Type*} [DecidableEq κ] {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (q : κ → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (hent : Summable (fun a => -(q a * Real.log (q a))))
    (φ : Fin N → κ → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (hβ : 0 < β)
    (hrep : ∀ i j, (A i j : ℂ) = ∑' a, conj (spectralZ q φ i a)*spectralZ q φ j a)
    (hmix : β^(2*k)*(∑ i, ∑ j, A i j^(2*k)) ≤ 4*(N : ℝ)) :
    Real.log ((N : ℝ)/4)/(k : ℝ) + 2*Real.log β +
      Real.log (k.factorial : ℝ)/(k : ℝ) - ((k : ℝ)-1)/2*sSup (Set.range q) ≤ entropy q := by
  apply weighted_count_bound hN hk q hq hs hent (expPhase φ) (expPhase_unit φ) A β hβ ?_ hmix
  intro i j
  rw [hrep]
  exact tsum_congr (spectralZ_gram_entry q hq φ i j)

#print axioms entropy_ge_neg_log_collision
#print axioms countable_gram_collision
#print axioms countMass_hasSum
#print axioms countable_multinomial_power
#print axioms countMass_first_moment
#print axioms countMass_second_moment
#print axioms factorial_expectation
#print axioms countMass_entropy_identity
#print axioms weighted_count_bound
#print axioms weighted_count_bound_phases

end
end SpectralEntropy.Count
