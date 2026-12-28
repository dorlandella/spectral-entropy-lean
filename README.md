# Sharp Spectral Entropy Bounds for Finite-Horizon Recurrence Suppression — Lean formalization

Source paper: David Orlandella, Independent Researcher, [Diderot preprint v1 (27 December 2026)](https://projectdiderot.com/papers/9964a2f8-d905-4dbc-b72b-41ccf6858866), CC BY 4.0 (paper only).

This project formalizes the numbered mathematical results of the paper. It does not certify empirical claims, originality, or the entire explanatory text. The core result minimizes conditional atomic Shannon entropy under a uniform finite-window Fourier bound; it covers countable atomic components with arbitrary atomless remainder and positive Borel probability measures.

## Scope and independent statement specification

* `Challenge.lean` imports only Mathlib and defines the unit circle, actual singleton atoms, their total mass, Fourier coefficient, extended nonnegative entropy and both admissible infima. Its three intentional `sorry` declarations are the statements being checked, **not** proofs.
* `Solution.lean` does not import Challenge. It defines the same public specification and proves its three statements by applying the existing proof library. The two-sided bound existentially quantifies the two O(1) constants and horizon, retaining eventual finiteness of both infima. The little-o is explicit. The proof library establishes explicit sufficient constants and witnesses.
* `SpectralEntropy/` contains the 13 proof modules. The proof library uses Lean module headers, public imports and exposed public sections. The module migration preserved the mathematical statements and proof bodies. The assessment of faithful argument correspondence remains a separate human task.
* The comparison configuration initially covers **Theorem 1 only**, not every other result. The remaining numbered results are checked through the ordinary Lean build and axiom audit. A certificate must state this distinction.

## Reproduce

Lean 4.36.0 and Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in the toolchain and Lake manifest. Install elan and Git on a Linux machine, and use the matching toolchain. Public dependency downloads may be needed.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
./verify.sh
lake build Challenge
lake comparator --config comparator.json
```

The solution branch has no intentional proof holes. Challenge is expected to emit exactly three missing-proof warnings. The proof sources set warnings-as-errors within Lean. The three deliberate Challenge proof holes are excluded from the Solution audit. The comparator standard-axiom allowlist is `propext`, `Quot.sound`, and `Classical.choice`. The comparator runs with its normal sandbox. On Lean >=4.35 Comparator is integrated into Lake; Diderot's acceptance of that successor format must be confirmed. See the [archived Comparator project](https://github.com/leanprover/comparator) and [Diderot documentation](https://projectdiderot.com/documentation). For a stricter optional audit with bundled external kernels, use `lake comparator --config comparator.json --paranoid` only where all dependencies and resources are available. Do not misrepresent a local audit as a registry certificate.

## Verification history

A separate ChatGPT research environment reproduced the earlier proof build and axiom checks before the module migration; the current module-based sources were then rebuilt and checked again. See the current module regression evidence and limitations below. This does not constitute independent human peer review.

## Other numbered results

| Paper | Proof library declaration(s), under SpectralEntropy |
|---|---|
| Theorem 1 | Measure.circle_infimum_lower, Measure.finite_circle_infimum_lower, Upper.circle_sharp_second_order, Upper.zero_entropy_infima, Upper.circle_second_order_bits |
| Lemma 2 | Finite.lemma2 (equivalent positive averaging) |
| Corollary 3 | Finite.cor3_nats, Finite.cor3_eq4, Finite.cor3_eq5, Finite.cor3_eq6 (pure atomic for Eq. 6) |
| Lemma 4 | Gram.one_sided_gram |
| rank/dimension consequence | Spectrum.gram_rank_lower, Spectrum.gram_rank_upper, Spectrum.gram_dimension |
| Lemma 5 | Gram.positive_mixed_power |
| Lemma 6 | Count.lemma6 |
| Corollary 7 | Finite.cor7 |
| Corollary 8 | Finite.cor8_limsup, Finite.cor8_sharp |
| Proposition 9 | MeasureGram.proposition9_eq14, MeasureGram.proposition9_eq15, MeasureGram.proposition9_eq16 |
| Sharp witnesses, numerical bound, finite-data ambiguity | MeasureGram.single_atom_cap, MeasureGram.sharp_singleton, MeasureGram.welch_squared, MeasureGram.example_16_4, MeasureGram.finite_data_ambiguity |

The standard complex unit-circle representation corresponds to the paper's angle quotient. The use of ENNReal preserves infinite entropy; finite real conversion in the little-o argument is justified by proved eventual finiteness. No additional regularity of the atomless component is required. Classical contextual and interpretive prose is not individually encoded.

## Attribution

David Orlandella originated and directed the research, formulated the motivating questions and constraints, critically evaluated the research and coordinated validation; he is the human author responsible for the paper. ChatGPT (OpenAI) substantially contributed to mathematical formulation, proof development, computations, formalization and manuscript preparation; a separate ChatGPT research environment independently reproduced the prior comparison package build, axiom reports, export fingerprints and direct kernel replay. Exact historical AI model versions are not fully documented. Gemini Deep Research (Google) independently assessed the earlier standalone principal theorem, including the mixed-spectrum proof, counterexamples and prior art, not every theorem or the Lean code. These are AI-assisted activities, not independent human peer review or an originality determination. Human review of statement and argument faithfulness is outstanding.

David Orlandella is the responsible maintainer of this repository. The repository's code and associated documentation are licensed under the [MIT License](LICENSE). The cited paper remains under CC BY 4.0; external dependencies retain their own licenses.

## Mathematical statement of record

For every fixed 0<a<p<=1, write c=(p-a)/p and x=ln ln T. For all sufficiently large integer T, both admissible entropy infima are finite, with lower bound c(x+2 ln x-ln ln x)-C1 and upper bound c(x+2 ln x)+C2, where C1,C2 and the threshold depend only on a,p. The lower expression is clipped to zero by the extended nonnegative-real representation (entropy is nonnegative). In bits the remainder after c X+2 c log2 X is little-o(log2 X), where X=log2 log2 T. For every 0<p<=a with p<=1 the two infima are zero, including the paper's regime a<1. The theorem concerns suppression at every sampled lag, not a time average or thermodynamic entropy. The third-order coefficient is not determined. Originality beyond the stated literature review is not certified.

The formalization is source-based: it translates the human-authored Diderot preprint, not a first presentation of the mathematics. No additional mathematical assumptions are intentionally added.

## Module-based verification

All 17 Lean source files have been converted to the module system required by Palomar. The largest has 876 physical lines; Challenge contains 68 lines (2,860 bytes). Reversing the mechanical header/import/visibility changes and removing one new explicit Mathlib import in Upper.lean reproduces every original Lean source exactly. That extra import restores access to an existing Mathlib lemma that was previously available transitively. No theorem, definition or proof body was changed.

The pinned toolchain rebuilt Solution and Challenge successfully, and the 245 axiom reports matched the original normalized reference with warnings treated as errors in the solution audit. The only Challenge warnings are the three intended holes. Normal Comparator remains blocked by the local sandbox. The full exported comparison of statements/definitions/axioms reached the kernel replay step but the sandbox blocked that subprocess. A separate direct replay of the new solution export with the bundled Lean checker exited 0. See evidence/module-regression-status.txt for exact results. No registry certificate is claimed.

## Verification limitations and reproducibility

- Complete a normal sandboxed Comparator run on the exact released commit using a compatible Linux environment; no sandbox bypass. Retain its log, exact exit and commit.
- Palomar requires the full immutable commit SHA, authenticated write access and truthful responsible-author/maintainer authorization. It has its own mechanical and editorial assessment; a local run does not constitute registry acceptance.
- Diderot requires public formalization and comparator references and actual human statement and argument faithfulness attestation. Confirm whether it accepts integrated Lake Comparator and the same repository for both references before issuing a certificate.
