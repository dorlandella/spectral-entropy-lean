module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators
open Finset
namespace SpectralEntropy.Phase
noncomputable section

def turn (t : ℝ) : ℝ := Int.fract (t / (2 * Real.pi))

def cell (m : ℕ) (hm : 0 < m) (t : ℝ) : Fin m :=
  ⟨⌊(m : ℝ) * turn t⌋₊, by
    apply Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)) |>.2
    exact mul_lt_of_lt_one_right (by exact_mod_cast hm) (Int.fract_lt_one _)⟩

def centered (m : ℕ) (hm : 0 < m) (t : ℝ) : ℝ :=
  2 * Real.pi * (turn t - ((cell m hm t).val + (1/2 : ℝ)) / m)

theorem centered_bound (m : ℕ) (hm : 0 < m) (t : ℝ) :
    |centered m hm t| ≤ Real.pi / m := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 ≤ (m : ℝ) * turn t := mul_nonneg mp.le (Int.fract_nonneg _)
  have h1 : ((cell m hm t).val : ℝ) ≤ m * turn t := Nat.floor_le hn
  have h2 : m * turn t < (cell m hm t).val + 1 := Nat.lt_floor_add_one _
  unfold centered
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hb : |turn t - ((cell m hm t).val + (1/2 : ℝ)) / m| ≤ 1 / (2*m) := by
    rw [abs_le]
    constructor
    · have h : ((cell m hm t).val : ℝ) / m ≤ turn t := (div_le_iff₀ mp).mpr (by linarith [h1, mul_comm (m : ℝ) (turn t)])
      have he : 1 / (2 * (m : ℝ)) = (1/2 : ℝ) / m := by ring
      rw [he, add_div]
      linarith
    · have h : turn t ≤ ((cell m hm t).val + 1 : ℝ) / m := (le_div_iff₀ mp).mpr (by linarith [h2.le, mul_comm (m : ℝ) (turn t)])
      have he : 1 / (2 * (m : ℝ)) = (1/2 : ℝ) / m := by ring
      rw [he, add_div]
      rw [add_div] at h
      have he2 : (1 : ℝ) / m = 2 * ((1/2 : ℝ)/m) := by ring
      linarith
  calc
    2 * Real.pi * |turn t - ((cell m hm t).val + (1/2 : ℝ)) / m| ≤
        2 * Real.pi * (1 / (2*m)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.pi / m := by ring

/-- Pigeonhole clustering counts distinct sample indices, not distinct tuples. -/
theorem phase_cluster {T k m N : ℕ} (hm : 0 < m)
    (hcap : m^k * N ≤ T+1) (θ : Fin k → ℝ) :
    ∃ n : Fin N → Fin (T+1), Function.Injective n ∧
      ∃ c : Fin k → Fin m, ∀ i l, cell m hm ((n i).val * θ l) = c l := by
  classical
  let f : Fin (T+1) → (Fin k → Fin m) := fun i l => cell m hm (i.val * θ l)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := f) (n := N) (by simpa using hcap)
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hc
  let e : s ≃ Fin N := Fintype.equivFinOfCardEq (by simpa using hcard)
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, c, ?_⟩
  intro i l
  have hi := hs (e.symm i).property
  exact congrFun (Finset.mem_filter.mp hi).2 l

/-- Centered phases in the same box preserve pairwise cosine exactly. -/
theorem centered_cos_sub (m : ℕ) (hm : 0 < m) (t u : ℝ)
    (h : cell m hm t = cell m hm u) :
    Real.cos (t-u) = Real.cos (centered m hm t - centered m hm u) := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have ht : t = 2 * Real.pi * (turn t + (⌊t/(2*Real.pi)⌋ : ℤ)) := by
    unfold turn
    rw [Int.fract_add_floor]
    field_simp
  have hu : u = 2 * Real.pi * (turn u + (⌊u/(2*Real.pi)⌋ : ℤ)) := by
    unfold turn
    rw [Int.fract_add_floor]
    field_simp
  have he : t-u = centered m hm t - centered m hm u +
      ((⌊t/(2*Real.pi)⌋ - ⌊u/(2*Real.pi)⌋ : ℤ) : ℝ) * (2*Real.pi) := by
    unfold centered
    rw [h, Int.cast_sub]
    linarith [ht, hu]
  rw [he, Real.cos_add_int_mul_two_pi]

/-- Positive averaging of a single cosine kernel in a centered arc. -/
theorem cos_gram_lower {N : ℕ} (m : ℕ) (hm : 2 ≤ m)
    (t : Fin N → ℝ) (ht : ∀ i, |t i| ≤ Real.pi / m) :
    (N : ℝ)^2 * Real.cos (Real.pi / m)^2 ≤
      ∑ i, ∑ j, Real.cos (t i - t j) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have mm : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : Real.pi / m ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) mm
  have hcn : 0 ≤ Real.cos (Real.pi / m) :=
    Real.cos_nonneg_of_mem_Icc ⟨by
      have h0 : 0 ≤ Real.pi / (m : ℝ) := by positivity
      linarith [Real.pi_pos], hd⟩
  have hc : ∀ i, Real.cos (Real.pi / m) ≤ Real.cos (t i) := by
    intro i
    calc
      _ ≤ Real.cos |t i| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (ht i)
      _ = _ := by simp only [Real.cos_abs]
  have hsum : (N : ℝ) * Real.cos (Real.pi / m) ≤ ∑ i, Real.cos (t i) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ => hc i))
  have hnon : 0 ≤ (N : ℝ) * Real.cos (Real.pi / m) := mul_nonneg (Nat.cast_nonneg _) hcn
  have his : (∑ i, ∑ j, Real.cos (t i - t j)) =
      (∑ i, Real.cos (t i))^2 + (∑ i, Real.sin (t i))^2 := by
    simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [his]
  have hsq := pow_le_pow_left₀ hnon hsum 2
  nlinarith [sq_nonneg (∑ i, Real.sin (t i))]

/-- Sum of entries of a unit-diagonal matrix under a one-sided ceiling. -/
theorem gram_mean_upper {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (a : ℝ) (hd : ∀ i, F i i = 1) (ho : ∀ i j, i ≠ j → F i j ≤ a) :
    (∑ i, ∑ j, F i j) ≤ (N : ℝ)^2 * a + N * (1-a) := by
  classical
  have hh : ∀ i j, F i j ≤ a + (if i = j then 1-a else 0) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [hd]
    · simpa [h] using ho i j h
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N)))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ => hh i j))
  simpa [Finset.sum_add_distrib, nsmul_eq_mul, pow_two, mul_assoc] using h

/-- Equation (11), expressed in the finite Gram model after phase clustering.
The residual R is arbitrary real PSD; no Fourier decay assumption. -/
theorem clustered_head_bound {N k m : ℕ} (hN : 0 < N) (hm : 2 ≤ m)
    (w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l)
    (t : Fin N → Fin k → ℝ) (ht : ∀ i l, |t i l| ≤ Real.pi / m)
    (R F : Matrix (Fin N) (Fin N) ℝ) (hR : R.PosSemidef)
    (hF : ∀ i j, F i j = (∑ l, w l * Real.cos (t i l - t j l)) + R i j)
    (a : ℝ) (hd : ∀ i, F i i = 1) (ho : ∀ i j, i ≠ j → F i j ≤ a) :
    (∑ l, w l) * Real.cos (Real.pi/m)^2 ≤ a + (1-a)/N := by
  have hres : 0 ≤ ∑ i, ∑ j, R i j := by
    simpa [dotProduct, Matrix.mulVec] using
      hR.dotProduct_mulVec_nonneg (fun _ : Fin N => (1 : ℝ))
  have hlow : (∑ l, w l * ((N : ℝ)^2 * Real.cos (Real.pi/m)^2)) ≤
      ∑ l, w l * (∑ i, ∑ j, Real.cos (t i l - t j l)) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (cos_gram_lower m hm (fun i => t i l) (fun i => ht i l)) (hw l)
  have hsum : (∑ i, ∑ j, F i j) =
      (∑ l, w l * (∑ i, ∑ j, Real.cos (t i l - t j l))) + ∑ i, ∑ j, R i j := by
    simp only [hF, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    calc
      (∑ i, ∑ j, ∑ l, w l * Real.cos (t i l - t j l)) =
          ∑ i, ∑ l, ∑ j, w l * Real.cos (t i l - t j l) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have hu := gram_mean_upper F a hd ho
  rw [hsum] at hu
  rw [← Finset.sum_mul] at hlow
  have hnp : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod : ((∑ l, w l) * Real.cos (Real.pi/m)^2) * (N : ℝ)^2 ≤
      (a + (1-a)/N) * (N : ℝ)^2 := by
    calc
      _ = (∑ l, w l) * ((N : ℝ)^2 * Real.cos (Real.pi/m)^2) := by ring
      _ ≤ (N : ℝ)^2 * a + N*(1-a) := by linarith
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right hprod (by positivity)


/-- Pigeonhole-and-PSD form of (11) before normalizing the residual.
The time matrix has all T+1 indices, including zero. -/
theorem phase_cluster_head {T k m N : ℕ} (hN : 0 < N) (hm : 2 ≤ m)
    (hcap : m^k * N ≤ T+1)
    (θ : Fin k → ℝ) (w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l)
    (R F : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) (hR : R.PosSemidef)
    (hF : ∀ i j, F i j = (∑ l, w l * Real.cos (i.val * θ l - j.val * θ l)) + R i j)
    (a : ℝ) (hd : ∀ i, F i i = 1) (ho : ∀ i j, i ≠ j → F i j ≤ a) :
    ∃ n : Fin N → Fin (T+1), Function.Injective n ∧
      (∑ l, w l) * Real.cos (Real.pi/m)^2 ≤ a + (1-a)/N ∧
      ∀ i j l, Real.cos ((n i).val * θ l - (n j).val * θ l) =
        Real.cos (centered m (by omega : 0 < m) ((n i).val * θ l) -
          centered m (by omega : 0 < m) ((n j).val * θ l)) := by
  obtain ⟨n, hn, c, hc⟩ := phase_cluster (by omega : 0 < m) hcap θ
  have hphase : ∀ i j l, Real.cos ((n i).val * θ l - (n j).val * θ l) =
        Real.cos (centered m (by omega : 0 < m) ((n i).val * θ l) -
          centered m (by omega : 0 < m) ((n j).val * θ l)) := by
    intro i j l
    apply centered_cos_sub
    rw [hc i l, hc j l]
  refine ⟨n, hn, ?_, hphase⟩
  apply clustered_head_bound hN hm w hw
    (fun i l => centered m (by omega : 0 < m) ((n i).val * θ l))
    (fun i l => centered_bound m (by omega : 0 < m) _) (R.submatrix n n)
    (F.submatrix n n) (hR.submatrix n) ?_ a (fun i => hd (n i))
    (fun i j hij => ho (n i) (n j) (fun he => hij (hn he)))
  intro i j
  change F (n i) (n j) = _
  rw [hF]
  simp only [hphase, Matrix.submatrix_apply]

/-- Exact scalar numerical step following equation (11). -/
theorem head_excess_bound (x a b : ℝ) (m N : ℕ)
    (hx : 1 ≤ x) (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hN : 4*x ≤ N) (hangle : (Real.pi / (m : ℝ))^2 ≤ 1/(4*x))
    (hcl : b * Real.cos (Real.pi / m)^2 ≤ a + (1-a)/N) :
    b - a ≤ 1/(3*x) := by
  have hxp : 0 < x := by linarith
  have hNp : 0 < (N : ℝ) := by linarith
  have hcos : 1 - 1/(4*x) ≤ Real.cos (Real.pi/m)^2 := by
    have hsin := Real.sin_sq_le_sq (x := Real.pi / (m : ℝ))
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hcos hb
  have href : (1-a)/(N : ℝ) ≤ (1-a)/(4*x) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hN
  have hstep : b*(1 - 1/(4*x)) ≤ a + (1-a)/(4*x) :=
    by linarith [hmul, hcl, href]
  have hpos : 0 < 4*x := by positivity
  have hbnd : (b-a)*(4*x-1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hstep hpos.le
    field_simp at h
    nlinarith
  have hden : 0 < 4*x-1 := by linarith
  have h1 : b-a ≤ 1/(4*x-1) := (le_div_iff₀ hden).mpr hbnd
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

/-- The scalar condition on the arc follows from the prescribed box scale. -/
theorem angle_scale (x : ℝ) (m : ℕ) (hx : 0 < x)
    (hm : 2 * Real.pi * Real.sqrt x ≤ m) :
    (Real.pi / (m : ℝ))^2 ≤ 1/(4*x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hmp : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hdiv : Real.pi / (m : ℝ) ≤ 1/(2 * Real.sqrt x) := by
    apply (div_le_div_iff₀ hmp (by positivity)).mpr
    linarith
  have h := pow_le_pow_left₀ (show 0 ≤ Real.pi / (m : ℝ) by positivity) hdiv 2
  convert h using 1
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hx.le]
  norm_num

/-- Equation (12), all constants and one-sided nature retained.
R/α is the normalized full residual, with α = 1-b. -/
theorem residual_ceiling {N k m : ℕ}
    (x a : ℝ) (hx : 0 < x)
    (hangle : (Real.pi / (m : ℝ))^2 ≤ 1/(4*x))
    (w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l)
    (t : Fin N → Fin k → ℝ) (ht : ∀ i l, |t i l| ≤ Real.pi / m)
    (hb : (∑ l, w l) < 1)
    (G F : Matrix (Fin N) (Fin N) ℝ)
    (hF : ∀ i j, F i j = (∑ l, w l * Real.cos (t i l - t j l)) +
        (1 - ∑ l, w l) * G i j)
    (ho : ∀ i j, i ≠ j → F i j ≤ a) :
    ∀ i j, i ≠ j →
      G i j ≤ (a - (∑ l, w l) + (∑ l, w l)/(2*x)) / (1 - ∑ l, w l) ∧
      G i j ≤ (max (a - ∑ l, w l) 0 + 1/x) / (1 - ∑ l, w l) := by
  intro i j hij
  let b : ℝ := ∑ l, w l
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun l _ => hw l
  have hα : 0 < 1-b := by dsimp [b]; linarith
  have hc : ∀ l, 1 - 1/(2*x) ≤ Real.cos (t i l - t j l) := by
    intro l
    have hdist : |t i l - t j l| ≤ 2 * (Real.pi / m) := by
      calc
        _ ≤ |t i l| + |t j l| := abs_sub _ _
        _ ≤ _ := by linarith [ht i l, ht j l]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2
    rw [sq_abs] at hsq
    have hscale : (t i l - t j l)^2 / 2 ≤ 1/(2*x) := by
      have he : 2 * (1/(4*x)) = 1/(2*x) := by ring
      nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := t i l - t j l)]
  have hsum : b * (1 - 1/(2*x)) ≤ ∑ l, w l * Real.cos (t i l - t j l) := by
    dsimp only [b]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hc l) (hw l)
  have hbound := ho i j hij
  rw [hF] at hbound
  change (∑ l, w l * Real.cos (t i l - t j l)) + (1-b) * G i j ≤ a at hbound
  change G i j ≤ (a-b+b/(2*x))/(1-b) ∧ G i j ≤ (max (a-b) 0 + 1/x)/(1-b)
  have hfirst : G i j ≤ (a-b+b/(2*x))/(1-b) := by
    apply (le_div_iff₀ hα).mpr
    have he : b*(1-1/(2*x)) = b-b/(2*x) := by ring
    rw [he] at hsum
    linarith [mul_comm (1-b) (G i j)]
  refine ⟨hfirst, hfirst.trans ?_⟩
  apply (div_le_div_iff_of_pos_right hα).mpr
  have hb2 : b ≤ 2 := by linarith
  have hfrac := (div_le_div_iff_of_pos_right (show 0 < 2*x by positivity)).mpr hb2
  have he : 2/(2*x) = 1/x := by ring
  rw [he] at hfrac
  linarith [le_max_left (a-b) (0 : ℝ)]


/-- The k largest atoms bound every remaining weight, even for infinite support. -/
theorem tail_weight_bound (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsort : Antitone w) (p : ℝ) (hs : HasSum w p)
    (k : ℕ) (hk : 0 < k) (i : ℕ) (hi : k ≤ i) :
    w i ≤ (∑ j ∈ Finset.range k, w j)/(k : ℝ) ∧
    w i ≤ p/(k : ℝ) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hhead : (∑ j ∈ Finset.range k, w j) ≤ p := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => hw j)
  have hh : (k : ℝ) * w i ≤ ∑ j ∈ Finset.range k, w j := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.range k)
      (fun j hj => hsort (le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hi)))
  have h1 : w i ≤ (∑ j ∈ Finset.range k, w j)/(k : ℝ) :=
    (le_div_iff₀ hkp).mpr (by linarith [mul_comm (k : ℝ) (w i)])
  exact ⟨h1, h1.trans ((div_le_div_iff_of_pos_right hkp).mpr hhead)⟩

/-- The weighted atomic entropy lower bound h_w ≥ (p-b) ln k
for the finite-entropy branch, including genuinely infinite support
and zero-padded finite support. -/
theorem tail_entropy_bound (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsort : Antitone w) (p : ℝ) (hp : 0 < p) (hs : HasSum w p)
    (he : Summable (fun i => -(w i * Real.log (w i/p))))
    (k : ℕ) (hk : 1 ≤ k) :
    (p - ∑ j ∈ Finset.range k, w j) * Real.log (k : ℝ) ≤
      ∑' i, -(w i * Real.log (w i/p)) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let e : ℕ → ℝ := fun i => -(w i * Real.log (w i/p))
  have hen : ∀ i, 0 ≤ e i := by
    intro i
    have hwi : w i ≤ p := by rw [← hs.tsum_eq]; exact hs.summable.le_tsum i (fun j _ => hw j)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i)
      (Real.log_nonpos (div_nonneg (hw i) hp.le) ((div_le_one hp).mpr hwi)))
  have hpoint : ∀ i : ℕ, w (i+k) * Real.log (k : ℝ) ≤ e (i+k) := by
    intro i
    by_cases hz : w (i+k) = 0
    · simp [e, hz]
    · have hwi : 0 < w (i+k) := lt_of_le_of_ne (hw _) (Ne.symm hz)
      have ht := (tail_weight_bound w hw hsort p hs k (by omega) (i+k) (by omega)).2
      have ht' : w (i+k)/p ≤ (k : ℝ)⁻¹ := by
        apply (div_le_iff₀ hp).mpr
        simpa [div_eq_mul_inv, mul_comm] using ht
      have hl := Real.log_le_log (div_pos hwi hp) ht'
      rw [Real.log_inv] at hl
      dsimp [e]
      nlinarith [mul_le_mul_of_nonneg_left hl hwi.le]
  have hsw := (summable_nat_add_iff k).mpr hs.summable
  have hse : Summable (fun i => e (i+k)) := (summable_nat_add_iff k).mpr he
  have hsum := (hsw.mul_right (Real.log (k : ℝ))).tsum_le_tsum hpoint hse
  rw [tsum_mul_right] at hsum
  have hsplit := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at hsplit
  have htail : (∑' i, w (i+k)) = p - ∑ j ∈ Finset.range k, w j := by linarith
  rw [htail] at hsum
  have hsplitE := he.sum_add_tsum_nat_add k
  change (∑ i ∈ Finset.range k, e i) + (∑' i, e (i+k)) = ∑' i, e i at hsplitE
  have hhead : 0 ≤ ∑ i ∈ Finset.range k, e i := Finset.sum_nonneg fun i _ => hen i
  change _ ≤ ∑' i, e i
  linarith

/-- The explicit tail-positivity threshold after (11). -/
theorem tail_positive (x a p b : ℝ) (hd : 0 < p-a)
    (hx : 0 < x) (hxlarge : 2/(3*(p-a)) < x)
    (hhead : b-a ≤ 1/(3*x)) : (p-a)/2 < p-b := by
  have h := (div_lt_iff₀ (show 0 < 3*(p-a) by positivity)).mp hxlarge
  have h' : 1/(3*x) < (p-a)/2 := by
    apply (div_lt_iff₀ (show 0 < 3*x by positivity)).mpr
    nlinarith
  linarith


/-- The box-capacity inequality for the manuscript's logarithmic k0
and square-root N, with m≥2. -/
theorem box_capacity (T m : ℕ) (hm : 2 ≤ m) :
    m ^ ⌊Real.log ((T : ℝ)+1)/(2*Real.log (m : ℝ))⌋₊ *
        ⌊Real.sqrt ((T : ℝ)+1)⌋₊ ≤ T+1 := by
  let v : ℝ := (T : ℝ)+1
  let k : ℕ := ⌊Real.log v/(2*Real.log (m : ℝ))⌋₊
  let N : ℕ := ⌊Real.sqrt v⌋₊
  have hv : 0 < v := by dsimp [v]; positivity
  have hv1 : 1 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hl := Real.log_pos hm1
  have hlog : 0 ≤ Real.log v := Real.log_nonneg hv1
  have hk : (k : ℝ) ≤ Real.log v/(2*Real.log (m : ℝ)) :=
    Nat.floor_le (div_nonneg hlog (by positivity))
  have hk2 := (le_div_iff₀ (show 0 < 2*Real.log (m : ℝ) by positivity)).mp hk
  have hpow : (m : ℝ)^k ≤ Real.sqrt v := by
    apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.2 hv)).mp
    rw [Real.log_pow, Real.log_sqrt hv.le]
    nlinarith
  have hn : (N : ℝ) ≤ Real.sqrt v := Nat.floor_le (Real.sqrt_nonneg _)
  have hprod := mul_le_mul hpow hn (Nat.cast_nonneg N) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt hv.le] at hprod
  change m^k * N ≤ T+1
  dsimp only [v] at hprod
  exact_mod_cast hprod

open MeasureTheory

/-- Cosine Gram of an arbitrary finite positive measure with measurable phases.
No atomlessness, density, decay or finite-support condition. -/
def measureGram {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (t : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ ω, Real.cos (t i ω - t j ω) ∂ν

theorem measureGram_psd {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ν : Measure Ω) [IsFiniteMeasure ν] (t : ι → Ω → ℝ)
    (ht : ∀ i, Measurable (t i)) : (measureGram ν t).PosSemidef := by
  classical
  have hi (i j : ι) : Integrable (fun ω => Real.cos (t i ω - t j ω)) ν := by
    apply (integrable_const (1 : ℝ) (μ := ν)).mono
      (Real.continuous_cos.measurable.comp ((ht i).sub (ht j))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t i ω - t j ω)
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, measureGram]
    congr 1
    funext ω
    rw [← Real.cos_neg (t j ω - t i ω), neg_sub]
  · intro x
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, measureGram]
    have hfun : ∀ i j, Integrable (fun ω => x i * (Real.cos (t i ω - t j ω) * x j)) ν :=
      fun i j => ((hi i j).mul_const (x j)).const_mul (x i)
    have he : (∑ i, ∑ j, x i * ((∫ ω, Real.cos (t i ω - t j ω) ∂ν) * x j)) =
        ∫ ω, ∑ i, ∑ j, x i * (Real.cos (t i ω - t j ω) * x j) ∂ν := by
      simp only [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfun i j)),
        integral_finsetSum _ (fun j _ => hfun _ j), integral_const_mul, integral_mul_const]
    rw [he]
    apply integral_nonneg
    intro ω
    have hsum : (∑ i, ∑ j, x i * (Real.cos (t i ω - t j ω) * x j)) =
        (∑ i, x i * Real.cos (t i ω))^2 + (∑ i, x i * Real.sin (t i ω))^2 := by
      simp only [Real.cos_sub, add_mul, mul_add, Finset.sum_add_distrib, pow_two,
        Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
        apply Finset.sum_congr rfl <;> intro j _ <;> ring
    change 0 ≤ ∑ i, ∑ j, x i * (Real.cos (t i ω - t j ω) * x j)
    rw [hsum]
    positivity

theorem measureGram_diag {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (t : ι → Ω → ℝ) (i : ι) :
    measureGram ν t i i = ν.real Set.univ := by
  simp [measureGram]


/-- Mixed real Fourier moments with a finite atomic head and an arbitrary
finite positive remainder on any measurable phase space. -/
def moment {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ν : Measure Ω) (φ : Ω → ℝ) (w θ : Fin k → ℝ) (u : ℝ) : ℝ :=
    (∑ l, w l * Real.cos (u * θ l)) + ∫ ω, Real.cos (u * φ ω) ∂ν

theorem moment_neg {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ν : Measure Ω) (φ : Ω → ℝ) (w θ : Fin k → ℝ) (u : ℝ) :
    moment ν φ w θ (-u) = moment ν φ w θ u := by
  simp only [moment, neg_mul, Real.cos_neg]

/-- From the actual real Fourier ceiling to the unit-diagonal time Gram
with the unrestricted positive residual. Thus the PSD hypothesis of
phase_cluster_head follows from measure positivity. -/
theorem fourier_phase_bounds {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (φ : Ω → ℝ) (hφ : Measurable φ)
    {T k m N : ℕ} (hN : 0 < N) (hm : 2 ≤ m)
    (hcap : m^k * N ≤ T+1)
    (θ w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hmass : (∑ l, w l) + ν.real Set.univ = 1)
    (a : ℝ) (ha : ∀ u : ℕ, 1 ≤ u → u ≤ T → moment ν φ w θ u ≤ a) :
    ∃ n : Fin N → Fin (T+1), Function.Injective n ∧
      (∑ l, w l) * Real.cos (Real.pi/m)^2 ≤ a + (1-a)/N ∧
      ∀ x : ℝ, 0 < x → (Real.pi / (m : ℝ))^2 ≤ 1/(4*x) →
      (∑ l, w l) < 1 →
      ∃ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef ∧ (∀ i, G i i = 1) ∧
        (∀ i j, G i j = (∫ ω, Real.cos ((n i).val * φ ω - (n j).val * φ ω) ∂ν) / (1-∑ l, w l)) ∧
        (∀ i j, i ≠ j →
          G i j ≤ (a - (∑ l, w l) + (∑ l, w l)/(2*x)) / (1-∑ l, w l) ∧
          G i j ≤ (max (a-∑ l, w l) 0 + 1/x) / (1-∑ l, w l)) := by
  let R : Matrix (Fin (T+1)) (Fin (T+1)) ℝ :=
    measureGram ν (fun i ω => (i.val : ℝ) * φ ω)
  let F : Matrix (Fin (T+1)) (Fin (T+1)) ℝ :=
    fun i j => moment ν φ w θ ((i.val : ℝ) - j.val)
  have hR : R.PosSemidef := measureGram_psd ν _ (fun i => measurable_const.mul hφ)
  have hF : ∀ i j, F i j = (∑ l, w l * Real.cos (i.val * θ l - j.val * θ l)) + R i j := by
    intro i j
    simp only [F, R, moment, measureGram, sub_mul]
  have hd : ∀ i, F i i = 1 := by
    intro i
    simp [F, moment, hmass]
  have hpos (i j : Fin (T+1)) (hij : j.val < i.val) : F i j ≤ a := by
    have h1 : 1 ≤ i.val-j.val := by omega
    have h2 : i.val-j.val ≤ T := by omega
    simpa [F, Nat.cast_sub hij.le] using ha (i.val-j.val) h1 h2
  have ho : ∀ i j, i ≠ j → F i j ≤ a := by
    intro i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · have h1 : F i j = F j i := by
        dsimp [F]
        rw [show (i.val : ℝ) - j.val = -((j.val : ℝ) - i.val) by ring, moment_neg]
      rw [h1]
      exact hpos j i h
    · exact hpos i j h
  obtain ⟨n, hn, hh, hphase⟩ := phase_cluster_head hN hm hcap θ w hw R F hR hF a hd ho
  refine ⟨n, hn, hh, ?_⟩
  intro x hx hangle hb
  let α : ℝ := 1 - ∑ l, w l
  have ha0 : 0 < α := by dsimp [α]; linarith
  let G : Matrix (Fin N) (Fin N) ℝ := α⁻¹ • R.submatrix n n
  have hG : G.PosSemidef := (hR.submatrix n).smul (inv_nonneg.mpr ha0.le)
  have hg (i j : Fin N) : G i j = R (n i) (n j) / α := by
    simp [G, Matrix.smul_apply, Matrix.submatrix_apply, div_eq_mul_inv, mul_comm]
  have hgd : ∀ i, G i i = 1 := by
    intro i
    rw [hg]
    have hRd : R (n i) (n i) = ν.real Set.univ := measureGram_diag _ _ _
    rw [hRd]
    have he : ν.real Set.univ = α := by dsimp [α]; linarith
    rw [he, div_self ha0.ne']
  refine ⟨G, hG, hgd, fun i j => hg i j, ?_⟩
  apply residual_ceiling x a hx hangle w hw
    (fun i l => centered m (by omega : 0 < m) ((n i).val * θ l))
    (fun i l => centered_bound m (by omega : 0 < m) _) hb G (F.submatrix n n)
  · intro i j
    change F (n i) (n j) = _
    rw [hF, hg]
    simp only [hphase]
    have he : α * (R (n i) (n j) / α) = R (n i) (n j) := by field_simp
    change _ + R (n i) (n j) = _ + α * (R (n i) (n j) / α)
    rw [he]
  · exact fun i j hij => ho (n i) (n j) (fun he => hij (hn he))


end
end SpectralEntropy.Phase

#print axioms SpectralEntropy.Phase.centered_bound
#print axioms SpectralEntropy.Phase.phase_cluster
#print axioms SpectralEntropy.Phase.centered_cos_sub
#print axioms SpectralEntropy.Phase.cos_gram_lower
#print axioms SpectralEntropy.Phase.gram_mean_upper
#print axioms SpectralEntropy.Phase.clustered_head_bound
#print axioms SpectralEntropy.Phase.phase_cluster_head
#print axioms SpectralEntropy.Phase.head_excess_bound
#print axioms SpectralEntropy.Phase.angle_scale
#print axioms SpectralEntropy.Phase.residual_ceiling
#print axioms SpectralEntropy.Phase.tail_weight_bound
#print axioms SpectralEntropy.Phase.tail_entropy_bound
#print axioms SpectralEntropy.Phase.tail_positive
#print axioms SpectralEntropy.Phase.box_capacity
#print axioms SpectralEntropy.Phase.measureGram_psd
#print axioms SpectralEntropy.Phase.measureGram_diag
#print axioms SpectralEntropy.Phase.moment_neg
#print axioms SpectralEntropy.Phase.fourier_phase_bounds
