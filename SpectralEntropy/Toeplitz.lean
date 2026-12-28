module

public import SpectralEntropy.Spectrum

@[expose] public section

/-! Manuscript. Toeplitz trace concentration. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open scoped BigOperators ComplexConjugate ENNReal ComplexOrder
open Matrix Finset Unitary MeasureTheory
open SpectralEntropy.Measure
namespace SpectralEntropy.Spectrum
noncomputable section

def lag (n m : ℕ) := n-m+(m-n)
theorem lag_of_le_right {n m : ℕ} (h : m≤n) : lag n m = n-m := by unfold lag; omega
theorem lag_of_le {n m : ℕ} (h : n≤m) : lag n m = m-n := by unfold lag; omega
theorem lag_comm (n m : ℕ) : lag n m = lag m n := by unfold lag; omega
@[simp] theorem lag_self (n : ℕ) : lag n n = 0 := by unfold lag; omega

/-- Exact lag multiplicities on a square integer window. -/
theorem lag_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, f (lag i j)) =
    2 * (∑ d ∈ range N, ((N:ℝ)-d)*f d) - (N:ℝ)*f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hcross : ∑ i ∈ range n, f (lag n i) =
        ∑ d ∈ range n, f (d+1) := by
      rw [← sum_range_reflect (fun d => f (d+1)) n]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [lag_of_le_right (by omega)]
      congr 1
      omega
    have hc' : ∑ i ∈ range n, f (lag i n) =
        ∑ i ∈ range n, f (lag n i) := by apply sum_congr rfl; intro i _; rw [lag_comm i n]
    have hn : ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f (lag i j) =
        (∑ i ∈ range n, ∑ j ∈ range n, f (lag i j)) +
        2*(∑ i ∈ range n, f (lag n i)) + f 0 := by
      simp only [sum_range_succ, sum_add_distrib, lag_self]
      rw [hc']
      ring
    rw [hn,ih,hcross]
    have hw : ∑ d ∈ range (n+1), (((n+1:ℕ):ℝ)-d)*f d =
        (∑ d ∈ range n, ((n:ℝ)-d)*f d) + (∑ d ∈ range (n+1),f d) := by
      rw [sum_range_succ (fun d => (((n+1:ℕ):ℝ)-d)*f d) n,
        sum_range_succ f n]
      simp only [Nat.cast_succ]
      have he : ∑ d ∈ range n, ((n:ℝ)+1-d)*f d =
          (∑ d ∈ range n, ((n:ℝ)-d)*f d) + ∑ d ∈ range n, f d := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      rw [he]
      ring
    rw [hw,sum_range_succ' f n]
    push_cast
    ring

/-- Form of (15) with the positive lags indexed by d+1. -/
theorem lag_sum_positive (f : ℕ → ℝ) (N : ℕ) (hN : 0<N) :
    (∑ i : Fin N, ∑ j : Fin N, f (lag i.val j.val)) =
    (N:ℝ)*f 0 + 2*(∑ d ∈ range (N-1), ((N:ℝ)-(d+1:ℕ))*f (d+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have he : (∑ i : Fin (n+1), ∑ j : Fin (n+1), f (lag i.val j.val)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f (lag i j) := by
    calc
      _ = ∑ i : Fin (n+1), ∑ j ∈ range (n+1), f (lag i.val j) := by
        apply sum_congr rfl
        intro i _
        exact Fin.sum_univ_eq_sum_range (fun j => f (lag i.val j)) (n+1)
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n+1), f (lag i j)) (n+1)
  rw [he,lag_sum,sum_range_succ']
  simp only [Nat.succ_sub_one,Nat.cast_zero,sub_zero]
  ring

/-- Toeplitz matrix with negative lags represented by conjugate symmetry. -/
def toeplitz (A : ℕ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (if j.val ≤ i.val then A (i.val-j.val) else conj (A (j.val-i.val)))/(N:ℂ)

theorem toeplitz_hermitian (A : ℕ → ℂ) (hA : A 0 = 1) (N : ℕ) :
    (toeplitz A N).IsHermitian := by
  ext i j
  change conj (toeplitz A N j i) = toeplitz A N i j
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [toeplitz,not_le.mpr h,le_of_lt h]
  · simp [toeplitz,h,hA]
  · simp [toeplitz,not_le.mpr h,le_of_lt h]

theorem toeplitz_trace (A : ℕ → ℂ) (hA : A 0 = 1) (N : ℕ) (hN : 0<N) :
    (toeplitz A N).trace = 1 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [Matrix.trace,Matrix.diag,toeplitz,hA,hn]

theorem trace_square_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (hR : R.IsHermitian) :
    ((R*R).trace).re = ∑ i, ∑ j, ‖R i j‖^2 := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have he : R j i = conj (R i j) := by
    have h := hR.apply j i
    exact h.symm
  rw [he,Complex.mul_conj']
  norm_cast

theorem toeplitz_norm (A : ℕ → ℂ) (N : ℕ) (i j : Fin N) :
    ‖toeplitz A N i j‖ = ‖A (lag i.val j.val)‖/(N:ℝ) := by
  by_cases hj : j.val ≤ i.val
  · simp [toeplitz,hj,lag_of_le_right hj]
  · have hi : i.val ≤ j.val := (lt_of_not_ge hj).le
    simp [toeplitz,hj,lag_of_le hi]

/-- Equation (15) for any actual positive-lag moments with A(0)=1. -/
theorem toeplitz_trace_square (A : ℕ → ℂ) (hA : A 0 = 1) (N : ℕ) (hN : 0<N) :
    ((toeplitz A N * toeplitz A N).trace).re =
      ((N:ℝ)+2*(∑ d ∈ range (N-1), ((N:ℝ)-(d+1:ℕ))*‖A (d+1)‖^2))/(N:ℝ)^2 := by
  rw [trace_square_norms _ (toeplitz_hermitian A hA N)]
  simp_rw [toeplitz_norm,div_pow,← sum_div]
  rw [lag_sum_positive (fun d => ‖A d‖^2) N hN]
  simp [hA]

#print axioms lag_sum
#print axioms lag_sum_positive
#print axioms toeplitz_hermitian
#print axioms toeplitz_trace
#print axioms trace_square_norms
#print axioms toeplitz_norm
#print axioms toeplitz_trace_square


section KyFan
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the r largest eigenvalues, using Mathlib's antitone enumeration. -/
def kyFan (R : Matrix ι ι ℂ) (hR : R.IsHermitian) (r : ℕ) : ℝ :=
    ∑ i ∈ (univ : Finset (Fin (Fintype.card ι))).filter (fun i => i.val<r),
      hR.eigenvalues₀ i

theorem eigs_reindex (R : Matrix ι ι ℂ) (hR : R.IsHermitian) :
    ∑ i,hR.eigenvalues₀ i = ∑ j,hR.eigenvalues j := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Fintype.sum_equiv e _ _ (fun i => by simp [Matrix.IsHermitian.eigenvalues,e])

theorem eigs_square_reindex (R : Matrix ι ι ℂ) (hR : R.IsHermitian) :
    ∑ i,hR.eigenvalues₀ i^2 = ∑ j,hR.eigenvalues j^2 := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Fintype.sum_equiv e _ _ (fun i => by simp [Matrix.IsHermitian.eigenvalues,e])

theorem eigs_nonneg (R : Matrix ι ι ℂ) (hP : R.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 ≤ hP.isHermitian.eigenvalues₀ i := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  simpa [Matrix.IsHermitian.eigenvalues,e] using hP.eigenvalues_nonneg (e i)

/-- Right-hand inequality (14) for all trace-one PSD matrices. -/
theorem kyFan_upper (R : Matrix ι ι ℂ) (hP : R.PosSemidef) (htr : R.trace = 1)
    (r : ℕ) (hr : r ≤ Fintype.card ι) (hn : 0<Fintype.card ι) :
    kyFan R hP.isHermitian r ≤ min 1 ((r:ℝ)/(Fintype.card ι:ℝ) +
      Real.sqrt ((r:ℝ)*((Fintype.card ι:ℝ)-r)/(Fintype.card ι:ℝ) *
      (((R*R).trace).re - 1/(Fintype.card ι:ℝ)))) := by
  let hR := hP.isHermitian
  let l := hR.eigenvalues₀
  let s := (univ : Finset (Fin (Fintype.card ι))).filter (fun i => i.val<r)
  have hs : s.card = r := by simp [s,Fin.card_filter_val_lt,min_eq_right hr]
  have ht : ∑ i,l i = 1 := by
    rw [show l = hR.eigenvalues₀ from rfl,eigs_reindex R hR]
    have hh := congrArg Complex.re hR.trace_eq_sum_eigenvalues
    simpa [htr,Complex.re_sum] using hh.symm
  have hsq : ∑ i,l i^2 = ((R*R).trace).re := by
    rw [show l = hR.eigenvalues₀ from rfl,eigs_square_reindex R hR]
    have hh := congrArg Complex.re (trace_square_eigs R hR)
    change ((R*R).trace).re = (∑ i, ((hR.eigenvalues i^2:ℝ):ℂ)).re at hh
    simpa only [Complex.re_sum,Complex.ofReal_re] using hh.symm
  have h := centered_concentration l s (by simpa using hn) (eigs_nonneg R hP) ht
  rw [hs,Fintype.card_fin,hsq] at h
  exact h

/-- A weighted sum of nonnegative ordered eigenvalues cannot exceed the sum
of the largest r when the weights are in [0,1] and their sum is at most r. -/
theorem weighted_top {n : ℕ} (l w : Fin n → ℝ)
    (hl : ∀ i, 0≤l i) (horder : Antitone l)
    (hw : ∀ i, 0≤w i ∧ w i≤1) (r : ℕ) (hr : r<n)
    (hs : ∑ i,w i ≤ (r:ℝ)) :
    ∑ i,w i*l i ≤ ∑ i ∈ (univ.filter (fun i : Fin n => i.val<r)), l i := by
  let c := l ⟨r,hr⟩
  let I : Fin n → ℝ := fun i => if i.val<r then 1 else 0
  have hc : 0≤c := hl _
  have hpt (i : Fin n) : w i*l i ≤ I i*l i + c*(w i-I i) := by
    by_cases hi : i.val<r
    · have hli : c≤l i := horder (show i≤⟨r,hr⟩ from hi.le)
      simp [I,hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr hli)]
    · have hli : l i≤c := horder (show (⟨r,hr⟩ : Fin n) ≤ i from le_of_not_gt hi)
      simp [I,hi]
      simpa only [mul_comm c (w i)] using mul_le_mul_of_nonneg_left hli (hw i).1
  have hI : ∑ i,I i = (r:ℝ) := by
    simp [I,Fin.card_filter_val_lt,min_eq_right hr.le]
  have hIl : ∑ i,I i*l i = ∑ i ∈ (univ.filter (fun i : Fin n => i.val<r)), l i := by
    simp [I,ite_mul,← sum_filter]
  have hh := sum_le_sum (s:=univ) (fun i _ => hpt i)
  rw [sum_add_distrib,hIl,← mul_sum,sum_sub_distrib,hI] at hh
  have he := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hs)
  linarith

#print axioms eigs_reindex
#print axioms eigs_square_reindex
#print axioms eigs_nonneg
#print axioms kyFan_upper
#print axioms weighted_top
end KyFan


section Projection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem unitary_trace (U : unitaryGroup ι ℂ) (A : Mat) :
    (conjStarAlgAut ℂ Mat U A).trace = A.trace := by
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul]

theorem unitary_psd (U : unitaryGroup ι ℂ) (A : Mat) (hA : A.PosSemidef) :
    (conjStarAlgAut ℂ Mat U A).PosSemidef := by
  rw [conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  exact hA.mul_mul_conjTranspose_same (U : Mat)

/-- Spectral support projection of any Hermitian matrix. -/
theorem support_projection (H : Mat) (hH : H.IsHermitian) :
    ∃ P : Mat, P.PosSemidef ∧ (1-P).PosSemidef ∧ P*P=P ∧ P*H=H ∧ P.trace=(H.rank:ℂ) := by
  classical
  let u := hH.eigenvectorUnitary
  let e := conjStarAlgAut ℂ Mat u
  let d : ι → ℂ := fun i => if hH.eigenvalues i=0 then 0 else 1
  let D := diagonal d
  let P := e D
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : hH.eigenvalues i=0 <;> simp [d,hi]
  have hD' : (1-D).PosSemidef := by
    change (1-diagonal d).PosSemidef
    rw [show (1:Mat)-diagonal d = diagonal (fun i => 1-d i) by
      ext i j
      by_cases hij : i=j
      · subst j; simp
      · simp [hij]]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ (1:ℂ)-d i
    by_cases hi : hH.eigenvalues i=0 <;> simp [d,hi]
  refine ⟨P,unitary_psd u D hD,?_,?_,?_,?_⟩
  · change (1-e D).PosSemidef
    rw [← map_one e,← map_sub]
    exact unitary_psd u (1-D) hD'
  · have hd : D*D=D := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : hH.eigenvalues i=0 <;> simp [d,hi]
    change e D*e D=e D
    rw [← map_mul,hd]
  · let E : Mat := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hE : H=e E := hH.spectral_theorem
    have hd : D*E=E := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : hH.eigenvalues i=0 <;> simp [d,hi]
    change e D*H=H
    rw [hE,← map_mul,hd]
  · change (conjStarAlgAut ℂ Mat u D).trace=_
    rw [unitary_trace,hH.rank_eq_card_non_zero_eigs,Matrix.trace_diagonal,Fintype.card_subtype]
    simp [d,Finset.sum_ite]

/-- Trace against a positive contraction is bounded by the largest r eigenvalues. -/
theorem contraction_kyFan (R P : Mat) (hR : R.PosSemidef)
    (hP : P.PosSemidef) (hP' : (1-P).PosSemidef)
    (r : ℕ) (hr : r<Fintype.card ι) (htr : P.trace.re ≤ (r:ℝ)) :
    (P*R).trace.re ≤ kyFan R hR.isHermitian r := by
  let h := hR.isHermitian
  let u := star h.eigenvectorUnitary
  let e := conjStarAlgAut ℂ Mat u
  let Q := e P
  let eqv : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w : Fin (Fintype.card ι) → ℝ := fun i => (Q (eqv i) (eqv i)).re
  have hQ : Q.PosSemidef := unitary_psd u P hP
  have hQ' : (1-Q).PosSemidef := by
    change (1-e P).PosSemidef
    rw [← map_one e,← map_sub]
    exact unitary_psd u _ hP'
  have hw (i : Fin (Fintype.card ι)) : 0≤w i ∧ w i≤1 := by
    constructor
    · exact (Complex.nonneg_iff.mp (hQ.diag_nonneg (i:=eqv i))).1
    · have hh := (Complex.nonneg_iff.mp (hQ'.diag_nonneg (i:=eqv i))).1
      change 0≤((1:Mat) (eqv i) (eqv i)-Q (eqv i) (eqv i)).re at hh
      simp [Complex.sub_re] at hh
      change (Q (eqv i) (eqv i)).re≤1
      linarith
  have ht : ∑ i,w i = P.trace.re := by
    calc
      _ = ∑ j, (Q j j).re := Equiv.sum_comp eqv (fun j => (Q j j).re)
      _ = Q.trace.re := by simp [Matrix.trace,Matrix.diag,Complex.re_sum]
      _ = _ := congrArg Complex.re (unitary_trace u P)
  have hd : e R = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have htrace : (P*R).trace.re = ∑ i,w i * h.eigenvalues₀ i := by
    calc
      _ = (e (P*R)).trace.re := (congrArg Complex.re (unitary_trace u (P*R))).symm
      _ = (Q*diagonal (RCLike.ofReal ∘ h.eigenvalues)).trace.re := by rw [map_mul,hd]
      _ = ∑ j, (Q j j).re * h.eigenvalues j := by
        simp [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,Complex.re_sum,Function.comp_def,Complex.mul_re]
      _ = _ := (Fintype.sum_equiv eqv _ _ (fun i => by
        simp [w,Matrix.IsHermitian.eigenvalues,eqv])).symm
  rw [htrace]
  exact weighted_top h.eigenvalues₀ w (eigs_nonneg R hR) h.eigenvalues₀_antitone hw r hr
    (ht.le.trans htr)

/-- Matrix form of the left Ky Fan inequality: PSD head and residual, with
rank bounded by r. No invertibility or nonsingularity is required. -/
theorem head_kyFan (R H : Mat) (hR : R.PosSemidef) (hH : H.PosSemidef)
    (hres : (R-H).PosSemidef) (r : ℕ) (hr : r<Fintype.card ι) (hRank : H.rank≤r) :
    H.trace.re ≤ kyFan R hR.isHermitian r := by
  obtain ⟨P,hP,hP',hPP,hPH,htr⟩ := support_projection H hH.isHermitian
  have htr' : P.trace.re ≤ (r:ℝ) := by
    rw [htr]
    exact_mod_cast hRank
  have hp := hres.mul_mul_conjTranspose_same P
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [hP.isHermitian.eq,trace_mul_cycle,hPP,mul_sub,trace_sub,hPH,Complex.sub_re] at hn
  exact (sub_nonneg.mp hn).trans (contraction_kyFan R P hR hP hP' r hr htr')

#print axioms unitary_trace
#print axioms unitary_psd
#print axioms support_projection
#print axioms contraction_kyFan
#print axioms head_kyFan
end Projection

end
end SpectralEntropy.Spectrum
