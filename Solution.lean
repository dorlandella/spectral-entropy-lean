module

public import SpectralEntropy

@[expose] public section

set_option autoImplicit false
open scoped ENNReal BigOperators Asymptotics Topology
open Set MeasureTheory Filter
namespace Recurrence
noncomputable section

abbrev Circle := {z : ℂ // ‖z‖ = 1}

def atoms (μ : Measure Circle) : Set Circle := {z | 0 < μ {z}}
def mass (μ : Measure Circle) : ℝ := (μ (atoms μ)).toReal
def fourier (μ : Measure Circle) (n : ℕ) : ℂ := ∫ z, z.val ^ n ∂μ

def atomicEntropy (μ : Measure Circle) : ℝ≥0∞ :=
  ∑' z : atoms μ, ENNReal.ofReal (-((μ {z.val}).toReal / mass μ) *
    Real.log ((μ {z.val}).toReal / mass μ))

def admissible (T : ℕ) (a p : ℝ) : Set ℝ≥0∞ :=
  {h | ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ mass μ = p ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖fourier μ n‖ ≤ a) ∧ h = atomicEntropy μ}

def finiteAdmissible (T : ℕ) (a p : ℝ) : Set ℝ≥0∞ :=
  {h | ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ mass μ = p ∧
    (atoms μ).Finite ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ T → ‖fourier μ n‖ ≤ a) ∧ h = atomicEntropy μ}

def J (T : ℕ) (a p : ℝ) : ℝ≥0∞ := sInf (admissible T a p)
def Jfinite (T : ℕ) (a p : ℝ) : ℝ≥0∞ := sInf (finiteAdmissible T a p)
def x (T : ℕ) : ℝ := Real.log (Real.log (T : ℝ))
def X (T : ℕ) : ℝ := Real.log (Real.log (T : ℝ) / Real.log 2) / Real.log 2

/-- Theorem 1, equation (2): constants may depend on a,p, but not T or μ. -/
theorem two_sided (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ C₁ C₂ : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let c := (p-a)/p
      let l := ENNReal.ofReal (c*(x T+2*Real.log (x T)-Real.log (Real.log (x T)))-C₁)
      let u := ENNReal.ofReal (c*(x T+2*Real.log (x T))+C₂)
      l ≤ J T a p ∧ J T a p ≤ u ∧
      l ≤ Jfinite T a p ∧ Jfinite T a p ≤ u ∧
      J T a p ≠ ⊤ ∧ Jfinite T a p ≠ ⊤ := by
  obtain ⟨T₀, h⟩ := SpectralEntropy.Upper.circle_sharp_second_order a p ha hap hp
  exact ⟨SpectralEntropy.Horizon.lowerError a p / p, SpectralEntropy.Upper.upperError, T₀, h⟩

/-- Theorem 1, zero-entropy case. -/
theorem zero_regime (T : ℕ) (a p : ℝ) (hp : 0 < p) (hpa : p ≤ a) (hp1 : p ≤ 1) :
    J T a p = 0 ∧ Jfinite T a p = 0 := by
  exact SpectralEntropy.Upper.zero_entropy_infima T a p hp hpa hp1

/-- Theorem 1, equation (3): actual little-o, in bits. -/
theorem second_order_bits (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    let c := (p-a)/p
    ((fun T => (J T a p).toReal/Real.log 2 - c*X T -
      2*c*(Real.log (X T)/Real.log 2))
        =o[atTop] (fun T => Real.log (X T)/Real.log 2)) ∧
    ((fun T => (Jfinite T a p).toReal/Real.log 2 - c*X T -
      2*c*(Real.log (X T)/Real.log 2))
        =o[atTop] (fun T => Real.log (X T)/Real.log 2)) := by
  exact SpectralEntropy.Upper.circle_second_order_bits a p ha hap hp

end
end Recurrence

#print axioms Recurrence.two_sided
#print axioms Recurrence.zero_regime
#print axioms Recurrence.second_order_bits
