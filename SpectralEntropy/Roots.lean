module

public import SpectralEntropy.MeasureGram
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
/-! Sharp one-atom and finite-data witnesses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open scoped BigOperators ENNReal ComplexConjugate
open Finset MeasureTheory SpectralEntropy.Measure SpectralEntropy.Upper SpectralEntropy.MeasureGram
namespace SpectralEntropy.MeasureGram
noncomputable section

def root (N : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))

theorem root_primitive (N : ℕ) (hN : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem root_norm (N : ℕ) : ‖root N‖ = 1 := by
  rw [root,Complex.norm_exp]
  simp [Complex.div_re]

def rootPoint (N : ℕ) (i : Fin N) : UnitCircle :=
  ⟨root N ^ i.val,by simp [norm_pow,root_norm]⟩

theorem rootPoint_injective (N : ℕ) (hN : 0 < N) : Function.Injective (rootPoint N) := by
  intro i j hij
  apply Fin.ext
  exact (root_primitive N hN).pow_inj i.isLt j.isLt (congrArg Subtype.val hij)

theorem root_sum_zero (N n : ℕ) (hn : 0 < n) (hnN : n < N) :
    ∑ i : Fin N, (rootPoint N i).val^n = 0 := by
  have h := root_primitive N (by omega)
  have hp : (root N ^ n)^N = 1 := by rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  have hne : root N ^ n ≠ 1 := by
    intro he
    have hd := (h.pow_eq_one_iff_dvd n).mp he
    exact (not_le_of_gt hnN) (Nat.le_of_dvd hn hd)
  have hg := geom_sum_mul (root N^n) N
  rw [hp,sub_self] at hg
  have hz : ∑ i ∈ range N, (root N^n)^i = 0 :=
    (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  rw [← Fin.sum_univ_eq_sum_range] at hz
  convert hz using 1
  apply sum_congr rfl
  intro i _
  change (root N ^ i.val)^n = (root N ^ n)^i.val
  rw [← pow_mul,← pow_mul,mul_comm]

def sharpWeight (N : ℕ) (a : ℝ) (i : Fin N) : ℝ :=
  (1-a)/(N:ℝ) + if i.val = 0 then a else 0

theorem sharpWeight_nonneg (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (i : Fin N) : 0 ≤ sharpWeight N a i := by
  unfold sharpWeight
  split <;> positivity

theorem sharpWeight_sum (N : ℕ) (hN : 0 < N) (a : ℝ) :
    ∑ i : Fin N, sharpWeight N a i = 1 := by
  let z : Fin N := ⟨0,hN⟩
  have h : ∑ i : Fin N, (if i.val=0 then a else 0) = a := by
    rw [sum_eq_single z]
    · simp [z]
    · intro i _ hi
      exact ite_eq_right (fun hv => hi (Fin.ext hv))
    · simp
  unfold sharpWeight
  rw [sum_add_distrib,h]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

def sharpMeasure (N : ℕ) (a : ℝ) : Measure UnitCircle :=
  finiteMix (rootPoint N) (sharpWeight N a) 1

theorem sharp_probability (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IsProbabilityMeasure (sharpMeasure N a) :=
  mix_probability _ _ 1 (sharpWeight_nonneg N a ha ha1) (sharpWeight_sum N hN a) le_rfl

theorem sharp_fourier (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) (hn : 0 < n) (hnN : n < N) : circleFourier (sharpMeasure N a) n = (a:ℂ) := by
  have hN : 0 < N := by omega
  let z : Fin N := ⟨0,hN⟩
  have hz : (rootPoint N z).val = 1 := by simp [rootPoint,z]
  rw [sharpMeasure,mix_fourier _ _ 1 (sharpWeight_nonneg N a ha ha1) le_rfl n hn]
  have hsplit (i : Fin N) :
      ((sharpWeight N a i:ℝ):ℂ)*(rootPoint N i).val^n =
      (((1-a)/(N:ℝ):ℝ):ℂ)*(rootPoint N i).val^n +
        (if i.val=0 then (a:ℂ)*(rootPoint N i).val^n else 0) := by
    unfold sharpWeight
    split <;> push_cast <;> ring
  simp_rw [hsplit]
  rw [sum_add_distrib,← mul_sum,root_sum_zero N n hn hnN,mul_zero,zero_add,sum_eq_single z]
  · simp [z,hz]
  · intro i _ hi
    exact ite_eq_right (fun hv => hi (Fin.ext hv))
  · simp

theorem sharp_singleton (N : ℕ) (hN : 0 < N) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ((sharpMeasure N a) {circleBase}).toReal = a+(1-a)/(N:ℝ) := by
  let z : Fin N := ⟨0,hN⟩
  have hz : rootPoint N z = circleBase := by apply Subtype.ext; simp [rootPoint,z,circleBase]
  rw [← hz,sharpMeasure,mix_singleton _ _ _ (rootPoint_injective N hN) z,
    ENNReal.toReal_ofReal (sharpWeight_nonneg N a ha ha1 z)]
  simp [sharpWeight,z,add_comm]

theorem grid_return (N : ℕ) (hN : 0 < N) :
    circleFourier (sharpMeasure N 0) N = 1 := by
  rw [sharpMeasure,mix_fourier _ _ 1 (sharpWeight_nonneg N 0 le_rfl (by norm_num)) le_rfl N hN]
  have he (i : Fin N) : (rootPoint N i).val^N = 1 := by
    change (root N^i.val)^N=1
    rw [← pow_mul,mul_comm,pow_mul,(root_primitive N hN).pow_eq_one,one_pow]
  simp_rw [he,mul_one]
  exact_mod_cast sharpWeight_sum N hN 0

/-- Section 5: a finite positive atomic grid and Haar have the same first N-1
moments but different Nth moments. -/
theorem finite_data_ambiguity (N : ℕ) (hN : 0 < N) :
    ∃ μ : Measure UnitCircle, IsProbabilityMeasure μ ∧
      (∀ n, 0 < n → n < N → circleFourier μ n = circleFourier haar n) ∧
      circleFourier μ N = 1 ∧ circleFourier haar N = 0 := by
  refine ⟨sharpMeasure N 0,sharp_probability N hN 0 le_rfl (by norm_num),?_,
    grid_return N hN,haar_fourier_zero N hN⟩
  intro n hn hnN
  rw [sharp_fourier N 0 le_rfl (by norm_num) n hn hnN,haar_fourier_zero n hn]
  norm_num

#print axioms root_primitive
#print axioms root_norm
#print axioms rootPoint_injective
#print axioms root_sum_zero
#print axioms sharpWeight_nonneg
#print axioms sharpWeight_sum
#print axioms sharp_probability
#print axioms sharp_fourier
#print axioms sharp_singleton
#print axioms grid_return
#print axioms finite_data_ambiguity

theorem grid_atomic (N : ℕ) (hN : 0 < N) : atomMass (sharpMeasure N 0) = 1 := by
  apply mix_atomMass _ _ 1 (rootPoint_injective N hN) _ (sharpWeight_sum N hN 0)
  intro i
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  simp [sharpWeight,hn]

theorem haar_atomMass_zero : atomMass haar = 0 := by
  unfold atomMass atomSet
  simp

/-- Single-atom bound, with the displayed simpler exact constant. -/
theorem single_atom_cap (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 < N) (a : ℝ) (ha : 0 ≤ a)
    (hc : ∀ n, 0 < n → n < N → ‖circleFourier μ n‖ ≤ a) (z : UnitCircle) :
    (μ {z}).toReal ≤ a+(1-a)/(N:ℝ) := by
  classical
  have h := proposition9_eq16 μ N 1 (by omega) hN {z} (by simp) a ha hc
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 0 ≤ (N:ℝ)-1 := by
    have h : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN.le
    linarith
  have hs : Real.sqrt ((1:ℝ)*((N:ℝ)-1)*((N:ℝ)-1)) = (N:ℝ)-1 := by
    rw [one_mul,← sq,Real.sqrt_sq hn1]
  have h' := h.trans (min_le_right _ _)
  simp only [coe_singleton,Nat.cast_one,hs] at h'
  calc
    _ ≤ (1+a*((N:ℝ)-1))/(N:ℝ) := h'
    _ = _ := by field_simp; ring

/-- The squared Welch bound when the selected atomic mass is one. -/
theorem welch_squared (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (N r : ℕ) (hr0 : 0 < r) (hr : r < N) (s : Finset UnitCircle) (hs : s.card ≤ r)
    (hb : (μ (s:Set UnitCircle)).toReal=1) (a : ℝ) (ha : 0 ≤ a)
    (hc : ∀ n, 0 < n → n < N → ‖circleFourier μ n‖ ≤ a) :
    ((N:ℝ)-r)/((r:ℝ)*((N:ℝ)-1)) ≤ a^2 := by
  have h := (proposition9_eq16 μ N r (by omega) hr s hs a ha hc).trans (min_le_right _ _)
  rw [hb] at h
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hd : 0 < (N:ℝ)-r := sub_pos.mpr (by exact_mod_cast hr)
  have hn1 : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<N by omega))
  have hp : 0 ≤ (r:ℝ)*((N:ℝ)-r)*((N:ℝ)-1) := by positivity
  have hh := (le_div_iff₀ hn).mp h
  have hh' : (N:ℝ)-r ≤ a*Real.sqrt ((r:ℝ)*((N:ℝ)-r)*((N:ℝ)-1)) := by linarith
  have hsq := pow_le_pow_left₀ hd.le hh' 2
  rw [mul_pow,Real.sq_sqrt hp] at hsq
  have he : ((N:ℝ)-r)*((N:ℝ)-r) ≤ ((N:ℝ)-r)*(a^2*((r:ℝ)*((N:ℝ)-1))) := by
    nlinarith only [hsq]
  exact (div_le_iff₀ (mul_pos hr' hn1)).2 (by
    have hcancel := le_of_mul_le_mul_left he hd
    simpa [mul_comm] using hcancel)

/-- Conservative strict numerical bound printed in the manuscript. -/
theorem example_16_4 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (s : Finset UnitCircle) (hs : s.card ≤ 4)
    (hc : ∀ n, 0 < n → n < 16 → ‖circleFourier μ n‖ ≤ (0.05:ℝ)) :
    (μ (s:Set UnitCircle)).toReal < (0.333853:ℝ) := by
  have h := (proposition9_eq16 μ 16 4 (by norm_num) (by norm_num) s hs (0.05:ℝ)
    (by norm_num) hc).trans (min_le_right _ _)
  norm_num at h
  have hr : Real.sqrt 720 < (26.83296:ℝ) := by
    apply (Real.sqrt_lt' (by norm_num : 0 < (26.83296:ℝ))).2
    norm_num
  linarith

#print axioms grid_atomic
#print axioms haar_atomMass_zero
#print axioms single_atom_cap
#print axioms welch_squared
#print axioms example_16_4

end
end SpectralEntropy.MeasureGram
