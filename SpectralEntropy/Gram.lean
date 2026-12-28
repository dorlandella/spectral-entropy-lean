module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section

/-!
Manuscript: one-sided Gram powers and positive mixed-power estimate.
The statements are for real matrices indexed by Fin N. Entrywise powers are not
ordinary matrix powers. Mathlib's Schur product theorem is used directly.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open Matrix
open scoped BigOperators

namespace SpectralEntropy.Gram

variable {ι : Type*}

/-- Entrywise powers, including the all-ones matrix at exponent zero. -/
def entryPow (G : Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  fun i j => G i j ^ m

theorem entryPow_psd {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    ∀ m : ℕ, (entryPow G m).PosSemidef := by
  intro m
  induction m with
  | zero =>
      convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ)) using 1
      ext i j
      simp [entryPow, Matrix.vecMulVec]
  | succ m ih =>
      convert ih.hadamard hG using 1
      ext i j
      simp [entryPow, Matrix.hadamard, pow_succ]

variable [Fintype ι]

/-- A real positive semidefinite matrix has a nonnegative total entry sum. -/
theorem sum_entries_nonneg {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    0 ≤ ∑ i, ∑ j, G i j := by
  simpa [dotProduct, Matrix.mulVec] using
    hG.dotProduct_mulVec_nonneg (fun _ : ι => (1 : ℝ))

omit [Fintype ι] in
/-- Every entry of a PSD unit-diagonal real matrix belongs to [-1,1]. -/
theorem unit_diag_entry_bounds {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (i j : ι) : -1 ≤ G i j ∧ G i j ≤ 1 := by
  have hsym : G j i = G i j := by simpa using hG.isHermitian.apply i j
  have h2 := hG.submatrix ![i, j]
  have hp := h2.dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
  have hm := h2.dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix, hdiag, hsym] at hp hm
  constructor <;> linarith

/-- Manuscript, one-sided Gram powers (Eq. even).
Using a pointwise bound for consecutive powers avoids splitting the finite sum by sign. -/
theorem one_sided_gram {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (δ : ℝ) (hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (hoff : ∀ i j, i ≠ j → G i j ≤ δ)
    (k : ℕ) (hk : 1 ≤ k) (hscale : (N : ℝ) * δ ^ (2*k-1) ≤ 1) :
    (∑ i, ∑ j, G i j ^ (2*k)) ≤ 4*(N : ℝ) := by
  classical
  let m : ℕ := 2*k-1
  have hnext : 2*k = m+1 := by dsimp [m]; omega
  have hm : Odd m := by
    refine ⟨k-1, ?_⟩
    dsimp [m]
    omega
  have hsum : 0 ≤ ∑ i, ∑ j, G i j ^ m :=
    sum_entries_nonneg (entryPow_psd hG m)
  have hd : 0 ≤ δ ^ m := pow_nonneg hδ₀.le _
  have hp (i j : Fin N) :
      G i j ^ (2*k) + G i j ^ m ≤
        (if i = j then (2 : ℝ) else 0) + 2 * δ ^ m := by
    by_cases he : i = j
    · subst j
      simp [hdiag]
      linarith
    · rw [ite_eq_right he, zero_add, hnext, pow_succ]
      rw [show G i j ^ m * G i j + G i j ^ m = G i j ^ m * (G i j + 1) by ring]
      obtain ⟨hl, hu⟩ := unit_diag_entry_bounds hG hdiag i j
      by_cases hx : 0 ≤ G i j
      · have hpow := pow_le_pow_left₀ hx (hoff i j he) m
        have hprod := mul_le_mul hpow (show G i j + 1 ≤ 2 by linarith)
          (show 0 ≤ G i j + 1 by linarith) hd
        linarith
      · have hodd : G i j ^ m ≤ 0 := hm.pow_nonpos (le_of_not_ge hx)
        have hn := mul_nonpos_of_nonpos_of_nonneg hodd (show 0 ≤ G i j + 1 by linarith)
        linarith
  have htotal :
      (∑ i, ∑ j, (G i j ^ (2*k) + G i j ^ m)) ≤
        ∑ i, ∑ j, ((if i = j then (2 : ℝ) else 0) + 2 * δ ^ m) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
  simp only [Finset.sum_add_distrib] at htotal
  have hdiagSum : (∑ i : Fin N, ∑ j : Fin N, if i = j then (2 : ℝ) else 0) = 2*(N : ℝ) := by
    simp [nsmul_eq_mul, mul_comm]
  have hconst : (∑ _i : Fin N, ∑ _j : Fin N, 2 * δ ^ m) = 2*(N : ℝ)*((N : ℝ)*δ^m) := by
    simp [nsmul_eq_mul]
    ring
  rw [hdiagSum, hconst] at htotal
  have hscale' : (N : ℝ) * δ ^ m ≤ 1 := hscale
  have hbound := mul_le_mul_of_nonneg_left hscale' (show 0 ≤ 2*(N : ℝ) by positivity)
  linarith

omit [Fintype ι] in
/-- PSD remainder in the entrywise expansion of a nonnegative mixture.
Induction is equivalent to the binomial/Schur argument in the manuscript,
including the endpoint β = 1. -/
theorem mixed_psd_remainder {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (m : ℕ) :
    (entryPow (β • A + (1-β) • C) m - β^m • entryPow A m).PosSemidef := by
  let G : Matrix ι ι ℝ := β • A + (1-β) • C
  have hG : G.PosSemidef := (hA.smul hβ₀).add (hC.smul (sub_nonneg.mpr hβ₁))
  change (entryPow G m - β^m • entryPow A m).PosSemidef
  induction m with
  | zero =>
      have hz : entryPow G 0 - β^0 • entryPow A 0 = (0 : Matrix ι ι ℝ) := by
        ext i j
        simp [entryPow]
      rw [hz]
      exact Matrix.PosSemidef.zero
  | succ m ih =>
      have hr := (ih.hadamard hG).add
        (((entryPow_psd hA m).hadamard hC).smul
          (mul_nonneg (pow_nonneg hβ₀ m) (sub_nonneg.mpr hβ₁)))
      convert hr using 1
      ext i j
      simp [entryPow, Matrix.hadamard, G, pow_succ]
      ring

/-- First inequality of the manuscript's mixed-power estimate. -/
theorem mixed_power_retention {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (m : ℕ) :
    β^m * (∑ i, ∑ j, A i j ^ m) ≤
      ∑ i, ∑ j, (β • A + (1-β) • C) i j ^ m := by
  have h := sum_entries_nonneg (mixed_psd_remainder hA hC β hβ₀ hβ₁ m)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, entryPow,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

/-- Manuscript, positive mixed-power estimate (Eq. decouple).
Both inequalities are proved; no individual overlap ceiling on A or C. -/
theorem positive_mixed_power {N : ℕ} (A C G : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hG : G.PosSemidef)
    (_haDiag : ∀ i, A i i = 1) (_hcDiag : ∀ i, C i i = 1)
    (hdiag : ∀ i, G i i = 1) (β : ℝ)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hMix : G = β • A + (1-β) • C)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hoff : ∀ i j, i ≠ j → G i j ≤ δ)
    (k : ℕ) (hk : 1 ≤ k) (hscale : (N : ℝ) * δ^(2*k-1) ≤ 1) :
    β^(2*k) * (∑ i, ∑ j, A i j ^ (2*k)) ≤ (∑ i, ∑ j, G i j ^ (2*k)) ∧
      (∑ i, ∑ j, G i j ^ (2*k)) ≤ 4*(N : ℝ) := by
  constructor
  · rw [hMix]
    exact mixed_power_retention hA hC β hβ₀.le hβ₁ (2*k)
  · exact one_sided_gram G hG hdiag δ hδ₀ hδ₁ hoff k hk hscale

#print axioms one_sided_gram
#print axioms positive_mixed_power
#print axioms mixed_power_retention

end SpectralEntropy.Gram
