module

public import SpectralEntropy.Upper
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Manuscript. Spectral concentration and rank consequences. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open scoped BigOperators ComplexConjugate
open Matrix Finset Unitary
namespace SpectralEntropy.Spectrum
noncomputable section

variable {K : Type*} [RCLike K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_square_eigs (A : Matrix ι ι K) (hA : A.IsHermitian) :
    (A*A).trace = ∑ i, (RCLike.ofReal (hA.eigenvalues i ^ 2) : K) := by
  let U := hA.eigenvectorUnitary
  let D : Matrix ι ι K := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have he : A = conjStarAlgAut K (Matrix ι ι K) U D := hA.spectral_theorem
  have hsq : A*A = conjStarAlgAut K (Matrix ι ι K) U (D*D) := by rw [map_mul, ← he]
  rw [hsq, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  simp [D, diagonal_mul_diagonal, Function.comp_def, pow_two]

theorem trace_square_real (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (A*A).trace = ∑ i, A i i * A i i + ∑ i, ∑ j ∈ univ.erase i, A i j ^ 2 := by
  classical
  unfold Matrix.trace
  simp only [Matrix.mul_apply, Matrix.diag]
  have he (i j : ι) : A j i = A i j := by simpa using hA.apply i j
  simp_rw [he, ← pow_two]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add _ (fun j => A i j ^ 2) (mem_univ i)]
  ring

theorem rank_trace_cauchy (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    A.trace^2 ≤ (A.rank:ℝ) * (A*A).trace := by
  let lam := hA.eigenvalues
  let s : Finset ι := univ.filter (fun i => lam i ≠ 0)
  have hcard : s.card = A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs]
    simp [s,lam,Fintype.card_subtype]
  have ht : A.trace = ∑ i ∈ s, lam i := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp [s,lam,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hz : hA.eigenvalues i = 0 <;> simp [hz]
  have hs : (A*A).trace = ∑ i ∈ s, lam i ^ 2 := by
    rw [trace_square_eigs A hA]
    simp [s,lam,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hz : hA.eigenvalues i = 0 <;> simp [hz]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) lam
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [ht,hs,← hcard]
  exact hc

theorem gram_rank_lower {N : ℕ} (hN : 0<N)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (hoff : ∀ i j, i≠j → G i j ≤ δ)
    (k : ℕ) (hk : 1≤k) (hscale : (N:ℝ)*δ^(2*k-1)≤1) :
    (N:ℝ)/4 ≤ ((SpectralEntropy.Gram.entryPow G k).rank:ℝ) := by
  let A := SpectralEntropy.Gram.entryPow G k
  have hA := SpectralEntropy.Gram.entryPow_psd hG k
  have ht : A.trace = (N:ℝ) := by simp [A,Matrix.trace,Matrix.diag,SpectralEntropy.Gram.entryPow,hdiag]
  have hs : (A*A).trace = ∑ i, ∑ j, G i j ^ (2*k) := by
    unfold Matrix.trace
    simp only [Matrix.mul_apply, Matrix.diag]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have he : G j i = G i j := by simpa using hG.isHermitian.apply i j
    simp [A,SpectralEntropy.Gram.entryPow,he,← pow_add, two_mul]
  have hcs := rank_trace_cauchy A hA.isHermitian
  have hpow := SpectralEntropy.Gram.one_sided_gram G hG hdiag δ hδ hδ1 hoff k hk hscale
  rw [ht,hs] at hcs
  have h := hcs.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(A.rank:ℝ)))
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).2
  nlinarith [mul_nonneg (by positivity : 0 ≤ (A.rank:ℝ)) hn.le]

/-- Multinomial factorization through the symmetric count space. -/
theorem gram_rank_upper {N D : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → Fin D → ℝ)
    (hv : ∀ i j, G i j = ∑ a, v i a * v j a) (k : ℕ) :
    (SpectralEntropy.Gram.entryPow G k).rank ≤ (D+k-1).choose k := by
  classical
  let B : Matrix (Fin N) (Sym (Fin D) k) ℝ := fun i s =>
    (s.val.countPerms:ℝ)*(s.val.map (v i)).prod
  let C : Matrix (Sym (Fin D) k) (Fin N) ℝ := fun s j => (s.val.map (v j)).prod
  have hfac : SpectralEntropy.Gram.entryPow G k = B*C := by
    ext i j
    unfold SpectralEntropy.Gram.entryPow
    rw [hv]
    rw [Finset.sum_pow, Finset.sym_univ, Matrix.mul_apply]
    apply sum_congr rfl
    intro s _
    simp [B,C,Multiset.prod_map_mul,mul_assoc]
  rw [hfac]
  calc
    (B*C).rank ≤ B.rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Sym (Fin D) k) := rank_le_card_width _
    _ = (D+k-1).choose k := by rw [Sym.card_sym_eq_choose,Fintype.card_fin]

#print axioms trace_square_eigs
#print axioms trace_square_real
#print axioms rank_trace_cauchy
#print axioms gram_rank_lower
#print axioms gram_rank_upper

/-- Centered spectral concentration for any set of r eigenvalue indices. -/
theorem centered_concentration (l : ι → ℝ) (s : Finset ι)
    (hn : 0 < Fintype.card ι) (hl : ∀ i, 0≤l i) (ht : ∑ i,l i = 1) :
    ∑ i ∈ s,l i ≤ min 1 ((s.card:ℝ)/(Fintype.card ι:ℝ) +
      Real.sqrt ((s.card:ℝ)*((Fintype.card ι:ℝ)-s.card)/(Fintype.card ι:ℝ) *
      ((∑ i,l i ^ 2) - 1/(Fintype.card ι:ℝ)))) := by
  classical
  let n : ℝ := Fintype.card ι
  let r : ℝ := s.card
  have hn' : 0<n := by dsimp [n]; exact_mod_cast hn
  let I : ι → ℝ := fun i => if i∈s then 1 else 0
  have hi : ∑ i,I i = r := by simp [I,r]
  have hii : ∑ i,I i ^ 2 = r := by
    simp_rw [show ∀ i, I i ^ 2 = I i from fun i => by by_cases h : i∈s <;> simp [I,h]]
    exact hi
  have hil : ∑ i,I i*l i = ∑ i∈s,l i := by
    simp [I,ite_mul]
  let x : ι → ℝ := fun i => I i-r/n
  let y : ι → ℝ := fun i => l i-1/n
  have hxy : ∑ i,x i*y i = (∑ i∈s,l i)-r/n := by
    calc
      _ = ∑ i, (I i*l i - I i*(1/n) - (r/n)*l i + (r/n)*(1/n)) := by
        apply sum_congr rfl; intro i _; dsimp [x,y]; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hil,← sum_mul,hi,← mul_sum,ht]
        simp only [sum_const,nsmul_eq_mul]
        change _ + n * (r/n*(1/n)) = _
        field_simp
        ring
  have hxx : ∑ i,x i ^ 2 = r*(n-r)/n := by
    calc
      _ = ∑ i,(I i ^ 2 - 2*(r/n)*I i + (r/n)^2) := by
        apply sum_congr rfl; intro i _; dsimp [x]; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,hii,← mul_sum,hi]
        simp only [sum_const,nsmul_eq_mul]
        change _ + n*(r/n)^2 = _
        field_simp
        ring
  have hyy : ∑ i,y i ^ 2 = (∑ i,l i ^ 2)-1/n := by
    calc
      _ = ∑ i,(l i ^ 2 - 2*(1/n)*l i + (1/n)^2) := by
        apply sum_congr rfl; intro i _; dsimp [y]; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,ht]
        simp only [sum_const,nsmul_eq_mul]
        change _ + n*(1/n)^2 = _
        field_simp
        ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  rw [hxy,hxx,hyy] at hcs
  have hnon : 0 ≤ r*(n-r)/n*((∑ i,l i^2)-1/n) := (sq_nonneg _).trans hcs
  have hroot := Real.sq_sqrt hnon
  have hroot' := Real.sqrt_nonneg (r*(n-r)/n*((∑ i,l i^2)-1/n))
  apply le_min
  · rw [← ht]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hl i)
  · change _ ≤ r/n + Real.sqrt _
    nlinarith

#print axioms centered_concentration


/-- The binomial rank constraint implies the manuscript's classical dimension inequality. -/
theorem dimension_from_choose (N D k : ℕ) (hN : 0<N) (hk : 1≤k)
    (h : (N:ℝ)/4 ≤ ((D+k-1).choose k : ℝ)) :
    (k:ℝ)/Real.exp 1 * ((N:ℝ)/4)^(1/(k:ℝ)) - k + 1 ≤ (D:ℝ) := by
  let m := D+k-1
  have hN' : 0<(N:ℝ)/4 := by positivity
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hm : 0<m := by
    by_contra! hz
    have hz' : m = 0 := by omega
    have hc : m.choose k = 0 := by rw [hz']; exact Nat.choose_eq_zero_of_lt (by omega)
    change (N:ℝ)/4 ≤ (m.choose k:ℝ) at h
    rw [hc,Nat.cast_zero] at h
    linarith
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hch : (N:ℝ)/4 ≤ (m:ℝ)^k/(k.factorial:ℝ) := by
    change (N:ℝ)/4 ≤ (m.choose k:ℝ) at h
    exact h.trans (by exact_mod_cast (Nat.choose_le_pow_div (α:=ℝ) k m))
  have hlog := Real.log_le_log hN' hch
  rw [Real.log_div (pow_ne_zero _ hm'.ne') (by positivity),Real.log_pow] at hlog
  have hfact := SpectralEntropy.Composition.log_factorial_lower k
  have hlog' : Real.log ((N:ℝ)/4)/(k:ℝ) ≤ Real.log (m:ℝ) - Real.log (k:ℝ) + 1 :=
    (div_le_iff₀ hk').2 (by linarith)
  have hroot : ((N:ℝ)/4)^(1/(k:ℝ)) ≤ Real.exp 1*((m:ℝ)/(k:ℝ)) := by
    calc
      _ = Real.exp (Real.log ((N:ℝ)/4)/(k:ℝ)) := by
        rw [Real.rpow_def_of_pos hN']; ring_nf
      _ ≤ Real.exp (Real.log (m:ℝ)-Real.log (k:ℝ)+1) := Real.exp_le_exp.mpr hlog'
      _ = _ := by
        rw [Real.exp_add,← Real.log_div hm'.ne' hk'.ne',Real.exp_log (div_pos hm' hk')]
        ring
  have hh := mul_le_mul_of_nonneg_left hroot (show 0≤(k:ℝ)/Real.exp 1 by positivity)
  have he : (k:ℝ)/Real.exp 1 * (Real.exp 1*((m:ℝ)/(k:ℝ))) = (m:ℝ) := by
    field_simp
  rw [he] at hh
  have hmcast : (m:ℝ) = (D:ℝ)+k-1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1≤D+k),Nat.cast_add,Nat.cast_one]
  linarith

theorem gram_dimension {N D : ℕ} (hN : 0<N)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (hoff : ∀ i j, i≠j → G i j ≤ δ)
    (k : ℕ) (hk : 1≤k) (hscale : (N:ℝ)*δ^(2*k-1)≤1)
    (v : Fin N → Fin D → ℝ) (hv : ∀ i j, G i j = ∑ a, v i a*v j a) :
    (k:ℝ)/Real.exp 1 * ((N:ℝ)/4)^(1/(k:ℝ)) - k + 1 ≤ (D:ℝ) := by
  exact dimension_from_choose N D k hN hk
    ((gram_rank_lower hN G hG hdiag δ hδ hδ1 hoff k hk hscale).trans
      (by exact_mod_cast gram_rank_upper G v hv k))

#print axioms dimension_from_choose
#print axioms gram_dimension

end
end SpectralEntropy.Spectrum
