module

public import SpectralEntropy.Gram
public import SpectralEntropy.Count

@[expose] public section

/-! Exact Manuscript Lemma 6 end-to-end, composing the already verified
Lemma 5 with the full countable-support entropy proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open Matrix
open scoped BigOperators ComplexConjugate
namespace SpectralEntropy.Count

/-- Equation (9) under all the hypotheses of Lemma 5 and the additional
spectral representation and finite Shannon entropy hypotheses of Lemma 6.
N is positive as required by the real logarithm of N/4 in the manuscript.
Classical decidability of equality on labels can always be supplied.
The theorem works for arbitrary label types, in particular finite/countable. -/
theorem lemma6 {κ : Type*} [DecidableEq κ] {N k : ℕ}
    (hN : 0 < N) (hk : 1 ≤ k)
    (A C G : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hG : G.PosSemidef)
    (haDiag : ∀ i, A i i = 1) (hcDiag : ∀ i, C i i = 1)
    (hgDiag : ∀ i, G i i = 1) (β : ℝ)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hMix : G = β • A + (1-β) • C)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hoff : ∀ i j, i ≠ j → G i j ≤ δ)
    (hscale : (N : ℝ) * δ^(2*k-1) ≤ 1)
    (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : HasSum q 1)
    (hent : Summable (fun a => -(q a * Real.log (q a))))
    (φ : Fin N → κ → ℝ)
    (hrep : ∀ i j, (A i j : ℂ) = ∑' a, conj (spectralZ q φ i a)*spectralZ q φ j a) :
    Real.log ((N : ℝ)/4)/(k : ℝ) + 2*Real.log β +
      Real.log (k.factorial : ℝ)/(k : ℝ) - ((k : ℝ)-1)/2*sSup (Set.range q) ≤ entropy q := by
  have h := SpectralEntropy.Gram.positive_mixed_power A C G hA hC hG haDiag hcDiag hgDiag β
    hβ₀ hβ₁ hMix δ hδ₀ hδ₁ hoff k hk hscale
  exact weighted_count_bound_phases hN hk q hq hs hent φ A β hβ₀ hrep (h.1.trans h.2)

#print axioms lemma6
#print lemma6

end SpectralEntropy.Count
