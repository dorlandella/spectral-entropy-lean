module

public import SpectralEntropy.Toeplitz

@[expose] public section
/-! Manuscript. Measure-level Proposition 9. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open scoped BigOperators ComplexConjugate ENNReal ComplexOrder
open Matrix Finset MeasureTheory SpectralEntropy.Measure SpectralEntropy.Spectrum
namespace SpectralEntropy.MeasureGram
noncomputable section

def kernel (N : ℕ) (z : UnitCircle) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => z.val^i.val * conj (z.val^j.val) / (N:ℂ)

def measureGram (μ : Measure UnitCircle) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ z, kernel N z i j ∂μ

theorem kernel_norm (N : ℕ) (z : UnitCircle) (i j : Fin N) :
    ‖kernel N z i j‖ = 1/(N:ℝ) := by
  simp [kernel,norm_pow,z.property]

theorem kernel_integrable (μ : Measure UnitCircle) [IsFiniteMeasure μ]
    (N : ℕ) (i j : Fin N) : Integrable (fun z => kernel N z i j) μ := by
  apply (integrable_const (1/(N:ℝ)) (μ:=μ)).mono
  · unfold kernel
    fun_prop
  · exact Filter.Eventually.of_forall fun z => by rw [kernel_norm,Real.norm_of_nonneg (by positivity)]

theorem kernel_psd (N : ℕ) (z : UnitCircle) : (kernel N z).PosSemidef := by
  let v : Fin N → ℂ := fun i => z.val^i.val
  have hc : 0 ≤ ((N:ℂ)⁻¹) := by
    rw [Complex.nonneg_iff]
    simp
  have h := (posSemidef_vecMulVec_self_star v).smul hc
  convert h using 1
  ext i j
  change z.val^i.val * conj (z.val^j.val) / (N:ℂ) =
    (N:ℂ)⁻¹ * (z.val^i.val * conj (z.val^j.val))
  rw [div_eq_mul_inv,mul_comm]

theorem integral_complex_nonneg {μ : Measure UnitCircle} {f : UnitCircle → ℂ}
    (hf : Integrable f μ) (hp : ∀ z, 0 ≤ f z) : 0 ≤ ∫ z, f z ∂μ := by
  rw [Complex.nonneg_iff]
  have hre : (∫ z, (f z).re ∂μ) = (∫ z, f z ∂μ).re := integral_re hf
  have him : (∫ z, (f z).im ∂μ) = (∫ z, f z ∂μ).im := integral_im hf
  rw [← hre,← him]
  constructor
  · exact integral_nonneg fun z => (Complex.nonneg_iff.mp (hp z)).1
  · have he : (fun z => (f z).im) = fun _ => 0 := funext fun z =>
      (Complex.nonneg_iff.mp (hp z)).2.symm
    rw [he,integral_zero]

theorem measureGram_psd (μ : Measure UnitCircle) [IsFiniteMeasure μ] (N : ℕ) :
    (measureGram μ N).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change conj (∫ z, kernel N z j i ∂μ) = ∫ z, kernel N z i j ∂μ
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (kernel_psd N z).isHermitian.apply i j)
  · intro x
    have hI (i j : Fin N) : Integrable (fun z => star (x i) * (kernel N z i j * x j)) μ :=
      ((kernel_integrable μ N i j).mul_const (x j)).const_mul (star (x i))
    have hsum (i : Fin N) : Integrable (fun z => ∑ j, star (x i) * (kernel N z i j * x j)) μ :=
      integrable_finsetSum _ fun j _ => hI i j
    have hh : Integrable (fun z => ∑ i, ∑ j, star (x i) * (kernel N z i j * x j)) μ :=
      integrable_finsetSum _ fun i _ => hsum i
    have hp (z : UnitCircle) : 0 ≤ ∑ i, ∑ j, star (x i) * (kernel N z i j * x j) := by
      simpa only [dotProduct,mulVec,Pi.star_apply,mul_sum] using
        (kernel_psd N z).dotProduct_mulVec_nonneg x
    have h := integral_complex_nonneg hh hp
    rw [integral_finsetSum _ (fun i _ => hsum i)] at h
    simp_rw [integral_finsetSum _ (fun j _ => hI _ j),integral_const_mul,integral_mul_const] at h
    simpa only [dotProduct,mulVec,Pi.star_apply,mul_sum,measureGram] using h

theorem kernel_diag (N : ℕ) (z : UnitCircle) (i : Fin N) :
    kernel N z i i = 1/(N:ℂ) := by
  unfold kernel
  rw [Complex.mul_conj']
  simp [norm_pow,z.property]

theorem measureGram_trace (μ : Measure UnitCircle) (N : ℕ) (hN : 0<N) :
    (measureGram μ N).trace = ((μ Set.univ).toReal:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Matrix.trace,Matrix.diag,measureGram,kernel_diag,integral_const,Complex.real_smul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  rfl

theorem kernel_lag (N : ℕ) (z : UnitCircle) (i j : Fin N) :
    kernel N z i j = (if j.val ≤ i.val then z.val^(i.val-j.val)
      else conj (z.val^(j.val-i.val)))/(N:ℂ) := by
  have hz (k : ℕ) : z.val^k * conj (z.val^k) = 1 := by
    rw [Complex.mul_conj']
    simp [norm_pow,z.property]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h,kernel]
    have he : z.val^i.val = z.val^(i.val-j.val)*z.val^j.val := by rw [← pow_add,Nat.sub_add_cancel h]
    rw [he,mul_assoc,hz,mul_one]
  · rw [ite_eq_right h,kernel]
    have hl : i.val ≤ j.val := (lt_of_not_ge h).le
    have he : z.val^j.val = z.val^(j.val-i.val)*z.val^i.val := by rw [← pow_add,Nat.sub_add_cancel hl]
    rw [he,map_mul]
    calc
      _ = (z.val^i.val * conj (z.val^i.val) * conj (z.val^(j.val-i.val)))/(N:ℂ) := by ring
      _ = _ := by rw [hz,one_mul]

theorem measureGram_toeplitz (μ : Measure UnitCircle) (N : ℕ) :
    measureGram μ N = toeplitz (circleFourier μ) N := by
  ext i j
  simp only [measureGram,kernel_lag,toeplitz,circleFourier]
  by_cases h : j.val ≤ i.val
  · simp only [h,ite_true,integral_div]
  · simp only [h,ite_false,integral_div,integral_conj]

theorem measureGram_split (μ : Measure UnitCircle) [IsFiniteMeasure μ] (N : ℕ)
    (s : Set UnitCircle) (hs : MeasurableSet s) :
    measureGram μ N = measureGram (μ.restrict s) N + measureGram (μ.restrict sᶜ) N := by
  ext i j
  change (∫ z, kernel N z i j ∂μ) =
    (∫ z, kernel N z i j ∂μ.restrict s) + (∫ z, kernel N z i j ∂μ.restrict sᶜ)
  rw [← integral_add_measure (kernel_integrable (μ.restrict s) N i j)
    (kernel_integrable (μ.restrict sᶜ) N i j),Measure.restrict_add_restrict_compl hs]

#print axioms kernel_norm
#print axioms kernel_integrable
#print axioms kernel_psd
#print axioms integral_complex_nonneg
#print axioms measureGram_psd
#print axioms measureGram_trace
#print axioms kernel_lag
#print axioms measureGram_toeplitz
#print axioms measureGram_split

/-- A finite selection of points, including possible zero-mass points,
is exactly a finite positive Dirac restriction. -/
theorem restrict_finset_dirac (μ : Measure UnitCircle) (s : Finset UnitCircle) :
    μ.restrict (s:Set UnitCircle) =
      Measure.sum (fun z : s => μ {z.val} • Measure.dirac z.val) := by
  classical
  have he : (s:Set UnitCircle) = ⋃ z ∈ s, ({z}:Set UnitCircle) := by ext z; simp
  rw [he, Measure.restrict_biUnion_finset (fun i _ j _ hij => Set.disjoint_singleton.mpr hij)
      (fun z => MeasurableSet.singleton z)]
  congr 1
  funext z
  exact Measure.restrict_singleton μ z.val

theorem restrictedGram_rank (μ : Measure UnitCircle) [IsFiniteMeasure μ] (N : ℕ)
    (s : Finset UnitCircle) :
    (measureGram (μ.restrict (s:Set UnitCircle)) N).rank ≤ s.card := by
  classical
  let B : Matrix (Fin N) s ℂ := fun i z => z.val.val^i.val
  let C : Matrix s (Fin N) ℂ := fun z j =>
    ((μ {z.val}).toReal:ℂ) * conj (z.val.val^j.val) / (N:ℂ)
  have he : measureGram (μ.restrict (s:Set UnitCircle)) N = B*C := by
    ext i j
    change (∫ z, kernel N z i j ∂μ.restrict (s:Set UnitCircle)) = ∑ z : s, B i z * C z j
    rw [restrict_finset_dirac]
    have hf := integral_sum_dirac (f := fun z : UnitCircle => kernel N z i j)
      (x := fun z : s => z.val) (c := fun z : s => μ {z.val}) (fun z => measure_ne_top μ {z.val})
    rw [hf,tsum_fintype]
    apply sum_congr rfl
    intro z _
    simp only [Complex.real_smul,kernel,B,C]
    ring
  rw [he]
  exact (rank_mul_le_left B C).trans (by simpa using rank_le_card_width B)

theorem circleFourier_zero (μ : Measure UnitCircle) [IsProbabilityMeasure μ] :
    circleFourier μ 0 = 1 := by simp [circleFourier]

/-- Full measure-level Equation (14). The finite set can include nonatoms;
this only weakens its cardinality constraint. -/
theorem proposition9_eq14 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (N r : ℕ) (hN : 0<N) (hr : r < N) (s : Finset UnitCircle) (hs : s.card≤ r) :
    let R := measureGram μ N
    ∃ hR : R.PosSemidef,
      (μ (s:Set UnitCircle)).toReal ≤ kyFan R hR.isHermitian r ∧
      kyFan R hR.isHermitian r ≤ min 1 ((r:ℝ)/(N:ℝ) +
        Real.sqrt ((r:ℝ)*((N:ℝ)-r)/(N:ℝ) * (((R*R).trace).re-1/(N:ℝ)))) := by
  dsimp only
  let R := measureGram μ N
  let H := measureGram (μ.restrict (s:Set UnitCircle)) N
  let hR := measureGram_psd μ N
  have hH := measureGram_psd (μ.restrict (s:Set UnitCircle)) N
  have hres : (R-H).PosSemidef := by
    dsimp [R,H]
    rw [measureGram_split μ N (s:Set UnitCircle) s.finite_toSet.measurableSet,add_sub_cancel_left]
    exact measureGram_psd (μ.restrict (s:Set UnitCircle)ᶜ) N
  have hrank := (restrictedGram_rank μ N s).trans hs
  have hlow := head_kyFan R H hR hH hres r (by simpa using hr) hrank
  have ht : H.trace = ((μ (s:Set UnitCircle)).toReal:ℂ) := by
    rw [show H=measureGram (μ.restrict (s:Set UnitCircle)) N from rfl,measureGram_trace _ _ hN,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  have htR : R.trace=1 := by rw [show R=measureGram μ N from rfl,measureGram_trace μ N hN,measure_univ]; simp
  refine ⟨hR,?_,?_⟩
  · rw [ht,Complex.ofReal_re] at hlow
    exact hlow
  · simpa using kyFan_upper R hR htR r (by simpa using hr.le) (by simpa using hN)

/-- Equation (15) for the actual circle measure. -/
theorem proposition9_eq15 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0<N) :
    let R := measureGram μ N
    ((R*R).trace).re =
    ((N:ℝ)+2*(∑ d ∈ range (N-1), ((N:ℝ)-(d+1:ℕ))*‖circleFourier μ (d+1)‖^2))/(N:ℝ)^2 := by
  dsimp only
  rw [measureGram_toeplitz]
  exact toeplitz_trace_square _ (circleFourier_zero μ) N hN

#print axioms restrict_finset_dirac
#print axioms restrictedGram_rank
#print axioms circleFourier_zero
#print axioms proposition9_eq14
#print axioms proposition9_eq15

theorem lag_weight_sum (N : ℕ) (hN : 0<N) :
    (∑ d ∈ range (N-1), ((N:ℝ)-(d+1:ℕ))) = (N:ℝ)*((N:ℝ)-1)/2 := by
  have h := lag_sum_positive (fun _ => (1:ℝ)) N hN
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  linarith

theorem toeplitz_cap (A : ℕ → ℂ) (hA : A 0=1) (N : ℕ) (hN : 0<N)
    (a : ℝ) (_ha : 0 ≤  a) (hcap : ∀ n, 0 < n → n < N → ‖A n‖≤ a) :
    ((toeplitz A N * toeplitz A N).trace).re - 1/(N:ℝ) ≤ a^2*((N:ℝ)-1)/(N:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hh : (∑ d ∈ range (N-1), ((N:ℝ)-(d+1:ℕ))*‖A (d+1)‖^2) ≤
      (N:ℝ)*((N:ℝ)-1)/2*a^2 := by
    rw [← lag_weight_sum N hN, sum_mul]
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    have hdn : d+1<N := by omega
    have hdreal : ((d+1:ℕ):ℝ)≤ (N:ℝ) := by exact_mod_cast hdn.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcap (d+1) (by omega) hdn) 2)
      (sub_nonneg.mpr hdreal)
  rw [toeplitz_trace_square A hA N hN]
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ (by positivity : 0<(N:ℝ)^2)).2
  have he : (a^2*((N:ℝ)-1)/(N:ℝ)+1/(N:ℝ))*(N:ℝ)^2 =
    (N:ℝ)+(N:ℝ)*((N:ℝ)-1)*a^2 := by field_simp; ring
  rw [he]
  linarith

theorem sqrt_cap (n r a t : ℝ) (hn : 0 < n) (hr : 0 ≤  r) (hrn : r≤ n)
    (hn1 : 1≤ n) (ha : 0 ≤  a) (ht : t≤ a^2*(n-1)/n) :
    Real.sqrt (r*(n-r)/n*t) ≤ a*Real.sqrt (r*(n-r)*(n-1))/n := by
  have hc : 0 ≤  r*(n-r)/n := by positivity
  have hc' : 0 ≤  r*(n-r)*(n-1) := by positivity
  have hsq := Real.sq_sqrt hc'
  have htarget : 0 ≤  a*Real.sqrt (r*(n-r)*(n-1))/n := by positivity
  apply (Real.sqrt_le_iff).2
  refine ⟨htarget,?_⟩
  have h := mul_le_mul_of_nonneg_left ht hc
  have he : (a*Real.sqrt (r*(n-r)*(n-1))/n)^2 =
      (r*(n-r)/n)*(a^2*(n-1)/n) := by
    rw [div_pow,mul_pow,hsq]
    field_simp
  rw [he]
  exact h

/-- Full sharp-ceiling consequence of Proposition 9, Equation (16). -/
theorem proposition9_eq16 (μ : Measure UnitCircle) [IsProbabilityMeasure μ]
    (N r : ℕ) (hN : 0<N) (hr : r < N) (s : Finset UnitCircle) (hs : s.card≤ r)
    (a : ℝ) (ha : 0 ≤  a) (hc : ∀ n, 0 < n → n < N → ‖circleFourier μ n‖≤ a) :
    (μ (s:Set UnitCircle)).toReal ≤ min 1
      (((r:ℝ)+a*Real.sqrt ((r:ℝ)*((N:ℝ)-r)*((N:ℝ)-1)))/(N:ℝ)) := by
  obtain ⟨hR,hl,hu⟩ := proposition9_eq14 μ N r hN hr s hs
  let R := measureGram μ N
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hrn : (r:ℝ)≤ (N:ℝ) := by exact_mod_cast hr.le
  have hn1 : 1≤ (N:ℝ) := by exact_mod_cast hN
  have ht : ((R*R).trace).re-1/(N:ℝ) ≤ a^2*((N:ℝ)-1)/(N:ℝ) := by
    dsimp [R]
    rw [measureGram_toeplitz]
    exact toeplitz_cap _ (circleFourier_zero μ) N hN a ha hc
  have h := sqrt_cap (N:ℝ) (r:ℝ) a _ hn (by positivity) hrn hn1 ha ht
  have hsum : (r:ℝ)/(N:ℝ) + a*Real.sqrt ((r:ℝ)*((N:ℝ)-r)*((N:ℝ)-1))/(N:ℝ) =
      ((r:ℝ)+a*Real.sqrt ((r:ℝ)*((N:ℝ)-r)*((N:ℝ)-1)))/(N:ℝ) := by rw [add_div]
  exact (hl.trans hu).trans (min_le_min_left 1 (by linarith))

#print axioms lag_weight_sum
#print axioms toeplitz_cap
#print axioms sqrt_cap
#print axioms proposition9_eq16

end
end SpectralEntropy.MeasureGram
