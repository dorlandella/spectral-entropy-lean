module

public import SpectralEntropy.Composition

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

open scoped BigOperators
open Finset MeasureTheory Filter
namespace SpectralEntropy.Horizon
noncomputable section
open SpectralEntropy.Composition

def horizonX (T : ℕ) : ℝ := Real.log (Real.log (T : ℝ))
def horizonU (T : ℕ) : ℝ := Real.log ((T : ℝ)+1)
def horizonM (T : ℕ) : ℕ := ⌈2*Real.pi*Real.sqrt (horizonX T)⌉₊
def horizonK₀ (T : ℕ) : ℕ := ⌊horizonU T/(2*Real.log (horizonM T : ℝ))⌋₊
def horizonN (T : ℕ) : ℕ := ⌊Real.sqrt ((T : ℝ)+1)⌋₊

theorem horizon_growth (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T) (hxe : Real.exp 1 ≤ horizonX T) :
    Real.exp (horizonX T) ≤ horizonU T ∧
    100*(horizonX T)^2 ≤ horizonU T ∧
    1 ≤ Real.log (horizonX T) ∧ Real.log (horizonX T) ≤ horizonX T := by
  let x := horizonX T
  change 600 ≤ x at hx
  have hx0 : 0 < x := by linarith
  have ht : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hlogt : 0 < Real.log (T:ℝ) := Real.log_pos ht
  have hex : Real.exp x = Real.log (T:ℝ) := Real.exp_log hlogt
  have hU : Real.exp x ≤ horizonU T := by
    rw [hex]
    exact Real.log_le_log (by positivity) (by linarith)
  have hc := Real.pow_div_factorial_le_exp x hx0.le 3
  norm_num at hc
  have hmul := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have hlarge : 100*x^2 ≤ horizonU T := by
    nlinarith [hU, hc]
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hxe
  exact ⟨hU,hlarge,hlog,by linarith [Real.log_le_sub_one_of_pos hx0]⟩

theorem horizon_m_bounds (T : ℕ) (hx : 600 ≤ horizonX T) :
    2 ≤ horizonM T ∧ 2*Real.pi*Real.sqrt (horizonX T) ≤ (horizonM T:ℝ) ∧
    Real.log (horizonX T)/2 ≤ Real.log (horizonM T:ℝ) ∧
    Real.log (horizonM T:ℝ) ≤ 2*Real.log (horizonX T) := by
  let x := horizonX T
  change 600 ≤ x at hx
  let m := horizonM T
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs1 : 1 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) hx0.le).mpr
    linarith
  have hsx : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hx0.le, mul_nonneg (sub_nonneg.mpr hs1) hs0.le]
  have hmlo : 2*Real.pi*Real.sqrt x ≤ (m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ) < 2*Real.pi*Real.sqrt x+1 :=
    Nat.ceil_lt_add_one_of_gt_neg_one (by linarith [mul_nonneg (show 0 ≤ 2*Real.pi by positivity) hs0.le])
  have hπ := Real.two_le_pi
  have hmul := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 2*Real.pi by linarith) hs0.le
  have hm2 : 2 ≤ m := by
    have hm2' : (2:ℝ) ≤ m := by linarith
    exact_mod_cast hm2'
  have hsm : Real.sqrt x ≤ (m:ℝ) := by linarith
  have hlog := Real.log_le_log hs0 hsm
  rw [Real.log_sqrt hx0.le] at hlog
  have hmu := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_le_four]) hs0.le
  have hmx : (m:ℝ) ≤ x^2 := by
    have hxy := mul_le_mul_of_nonneg_right (show (9:ℝ) ≤ x by linarith) hx0.le
    linarith
  have hloghi := Real.log_le_log (show 0 < (m:ℝ) by linarith) hmx
  rw [Real.log_pow] at hloghi
  exact ⟨hm2,hmlo,hlog,by simpa using hloghi⟩

theorem horizon_N_bounds (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T) (hxe : Real.exp 1 ≤ horizonX T) :
    4*horizonX T ≤ (horizonN T:ℝ) ∧
    horizonU T/3 ≤ Real.log (horizonN T:ℝ) ∧
    Real.log (horizonN T:ℝ) ≤ horizonU T/2 := by
  let x := horizonX T
  change 600 ≤ x at hx
  let U := horizonU T
  let N := horizonN T
  let v := (T:ℝ)+1
  let S := Real.sqrt v
  have hx0 : 0 < x := by linarith
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨_,hU,_,_⟩ := horizon_growth T hT hx hxe
  have hvbig : 100*x^2 ≤ v := by
    have h := Real.log_le_sub_one_of_pos hv
    change 100*x^2 ≤ U at hU
    change Real.log v ≤ v-1 at h
    change 100*x^2 ≤ v
    dsimp [U,horizonU,v] at *
    linarith
  have hS : 10*x ≤ S := by
    apply (Real.le_sqrt (by positivity) hv.le).mpr
    nlinarith
  have hs0 : 0 < S := Real.sqrt_pos.2 hv
  have hNhi : (N:ℝ) ≤ S := Nat.floor_le (Real.sqrt_nonneg _)
  have hNlo : S < (N:ℝ)+1 := Nat.lt_floor_add_one S
  have hNmid : S/2 ≤ (N:ℝ) := by linarith
  have hN0 : 0 < (N:ℝ) := by linarith
  have hloglo := Real.log_le_log (show 0 < S/2 by positivity) hNmid
  have hloghi := Real.log_le_log hN0 hNhi
  have hSU : Real.log S = U/2 := Real.log_sqrt hv.le
  rw [Real.log_div hs0.ne' (by norm_num), hSU] at hloglo
  rw [hSU] at hloghi
  have hln2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hUlarge : 6 ≤ U := by
    change 100*x^2 ≤ U at hU
    nlinarith
  exact ⟨by linarith,by linarith, hloghi⟩

theorem horizon_k0_bounds (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T) (hxe : Real.exp 1 ≤ horizonX T) :
    1 ≤ horizonK₀ T ∧
    horizonU T/(8*Real.log (horizonX T)) ≤ (horizonK₀ T:ℝ) ∧
    horizonX T-Real.log (Real.log (horizonX T))-Real.log 8 ≤ Real.log (horizonK₀ T:ℝ) := by
  let x := horizonX T
  change 600 ≤ x at hx
  let U := horizonU T
  let k₀ := horizonK₀ T
  let m := horizonM T
  let u := Real.log x
  obtain ⟨hUexp,hUbig,hu, hux⟩ := horizon_growth T hT hx hxe
  obtain ⟨_,_,hml,hmh⟩ := horizon_m_bounds T hx
  have hu0 : 0 < u := by linarith
  have hml0 : 0 < Real.log (m:ℝ) := by linarith
  have hU0 : 0 < U := by linarith [Real.exp_pos x]
  have hfloor : U/(2*Real.log (m:ℝ)) < (k₀:ℝ)+1 := Nat.lt_floor_add_one _
  have hratio : U/(4*u) ≤ U/(2*Real.log (m:ℝ)) :=
    div_le_div_of_nonneg_left hU0.le (by positivity) (by linarith)
  have hbig : 8*u ≤ U := by
    change 100*x^2 ≤ U at hUbig
    change u ≤ x at hux
    nlinarith
  have hhalf : 1 ≤ U/(8*u) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hr : U/(4*u) = 2*(U/(8*u)) := by ring
  have hklo : U/(8*u) ≤ (k₀:ℝ) := by linarith
  have hk1 : 1 ≤ k₀ := by
    have h : (1:ℝ) ≤ k₀ := hhalf.trans hklo
    exact_mod_cast h
  have hexlo : Real.exp x/(8*u) ≤ (k₀:ℝ) :=
    (div_le_div_of_nonneg_right hUexp (by positivity)).trans hklo
  have hlog := Real.log_le_log (show 0 < Real.exp x/(8*u) by positivity) hexlo
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity : (8*u:ℝ) ≠ 0),
    Real.log_exp,Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hu0.ne'] at hlog
  exact ⟨hk1,hklo,by linarith⟩

/-- The manuscript ceiling exponent obeys all three numerical inputs to Composition. -/
theorem gram_horizon_estimates (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T)
    (hxe : Real.exp 1 ≤ horizonX T) (δ p a b : ℝ) (ha : 0 < a) (hap : a < p)
    (hr : (p-a)/2 < p-b)
    (hl₁ : Real.log (horizonX T)/2 ≤ Real.log (1/δ))
    (hl₂ : Real.log (1/δ) ≤ Real.log (horizonX T)) :
    let k := gramExponent (horizonN T) δ
    let x := horizonX T
    let k₀ := horizonK₀ T
    horizonU T/(6*Real.log x) ≤ (k:ℝ) ∧
    (k:ℝ) ≤ horizonU T/Real.log x ∧
    x-Real.log (Real.log x)-Real.log 6 ≤ Real.log (k:ℝ) ∧
    2*Real.log (1/δ)-1 ≤ Real.log ((horizonN T:ℝ)/4)/(k:ℝ) ∧
    ((k:ℝ)-1)/2*(p/(2*(p-b)*(k₀:ℝ))) ≤ 4*p/(p-a) := by
  dsimp only
  let x := horizonX T
  let U := horizonU T
  let A := Real.log (horizonN T:ℝ)
  let u := Real.log x
  let ell := Real.log (1/δ)
  let k := gramExponent (horizonN T) δ
  let k₀ := horizonK₀ T
  let N := horizonN T
  change 600 ≤ x at hx
  change u/2 ≤ ell at hl₁
  change ell ≤ u at hl₂
  obtain ⟨hUexp,hUbig,hu,hux⟩ := horizon_growth T hT hx hxe
  obtain ⟨hN,hAl,hAu⟩ := horizon_N_bounds T hT hx hxe
  obtain ⟨hk₀,hk₀lo,_⟩ := horizon_k0_bounds T hT hx hxe
  change Real.exp x ≤ U at hUexp
  change 100*x^2 ≤ U at hUbig
  change 1 ≤ u at hu
  change u ≤ x at hux
  change 4*x ≤ (N:ℝ) at hN
  change U/3 ≤ A at hAl
  change A ≤ U/2 at hAu
  change U/(8*u) ≤ (k₀:ℝ) at hk₀lo
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hl0 : 0 < ell := by linarith
  have hU0 : 0 < U := by linarith [Real.exp_pos x]
  have hA0 : 0 < A := by linarith
  have hN0 : 0 < (N:ℝ) := by linarith
  have hroundlo : (1+A/ell)/2 ≤ (k:ℝ) := Nat.le_ceil _
  have hroundhi : (k:ℝ) < (1+A/ell)/2+1 :=
    Nat.ceil_lt_add_one_of_gt_neg_one (by linarith [div_nonneg hA0.le hl0.le])
  have hlower : U/(6*u) ≤ (k:ℝ) := by
    have h1 : U/3/u ≤ A/u := div_le_div_of_nonneg_right hAl hu0.le
    have h2 : A/u ≤ A/ell := div_le_div_of_nonneg_left hA0.le hl0 hl₂
    have h3 : U/(6*u) = (U/3/u)/2 := by ring
    linarith
  have hupper : (k:ℝ) ≤ U/u := by
    have h1 : A/ell ≤ A/(u/2) := div_le_div_of_nonneg_left hA0.le (by positivity) hl₁
    have h2 : A/(u/2) ≤ (U/2)/(u/2) := div_le_div_of_nonneg_right hAu (by positivity)
    have h3 : (U/2)/(u/2) = U/u := by ring
    have hUu : 3*u ≤ U := by nlinarith
    have h4 : 3 ≤ U/u := (le_div_iff₀ hu0).2 (by linarith)
    linarith
  have hlog := Real.log_le_log (show 0 < Real.exp x/(6*u) by positivity)
    ((div_le_div_of_nonneg_right hUexp (by positivity)).trans hlower)
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity : (6*u:ℝ) ≠ 0),
    Real.log_exp, Real.log_mul (by norm_num : (6:ℝ) ≠ 0) hu0.ne'] at hlog
  have hkpos : 0 < (k:ℝ) := (div_pos hU0 (by positivity)).trans_le hlower
  have hxk : 4*x ≤ (k:ℝ) := by
    have hh : 4*x ≤ U/(6*u) := by
      apply (le_div_iff₀ (by positivity : 0 < (6*u:ℝ))).mpr
      have hm := mul_le_mul_of_nonneg_left hux hx0.le
      nlinarith
    exact hh.trans hlower
  have hroundmul : 2*ell*(k:ℝ) ≤ A+3*ell := by
    have h := (lt_div_iff₀ hl0).mp (show 2*(k:ℝ)-3 < A/ell by linarith)
    nlinarith
  have hln4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hratio : 2*ell-1 ≤ Real.log ((N:ℝ)/4)/(k:ℝ) := by
    apply (le_div_iff₀ hkpos).mpr
    rw [Real.log_div hN0.ne' (by norm_num)]
    change (2*ell-1)*(k:ℝ) ≤ A-Real.log 4
    linarith
  have hk₀0 : 0 < (k₀:ℝ) := by exact_mod_cast (show 0 < k₀ by omega)
  have h8 : (k:ℝ) ≤ 8*(k₀:ℝ) := by
    have h : U/u = 8*(U/(8*u)) := by ring
    linarith
  have hd : 0 < p-a := by linarith
  have hp : 0 < p := by linarith
  have hr0 : 0 < p-b := by linarith
  have hfactor : (k:ℝ)-1 ≤ 8*(k₀:ℝ) := by linarith
  have hpen : ((k:ℝ)-1)/2*(p/(2*(p-b)*(k₀:ℝ))) ≤ 4*p/(p-a) := by
    calc
      _ ≤ (8*(k₀:ℝ))/2*(p/(2*(p-b)*(k₀:ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*p/(p-b) := by field_simp [hk₀0.ne',hr0.ne']; norm_num
      _ ≤ 4*p/(p-a) := by
        apply (div_le_div_iff₀ hr0 hd).mpr
        nlinarith [mul_le_mul_of_nonneg_left hr.le hp.le]
  exact ⟨hlower,hupper,by linarith,hratio,hpen⟩

/-- The head bound for the same exact finite model used in the linked proof. -/
theorem head_bound_exact (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p a : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) (hs : HasSum w p)
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T) (hxe : Real.exp 1 ≤ horizonX T)
    (hFourier : ∀ u : ℕ, 1 ≤ u → u ≤ T →
        (∑' i, w i * Real.cos ((u:ℝ)*θ i)) + (1-p)*∫ t, Real.cos ((u:ℝ)*t) ∂σ ≤ a) :
    head w (horizonK₀ T)-a ≤ 1/(3*horizonX T) := by
  let x := horizonX T
  let k₀ := horizonK₀ T
  let m := horizonM T
  let N := horizonN T
  let b := head w k₀
  have hxp : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hm,hangle,_,_⟩ := horizon_m_bounds T hx
  obtain ⟨hN,_,_⟩ := horizon_N_bounds T hT hx hxe
  have hcap : m^k₀*N ≤ T+1 := SpectralEntropy.Phase.box_capacity T m hm
  have hNpos : 0 < N := by
    have h : (0:ℝ) < N := by change 4*x ≤ (N:ℝ) at hN; linarith
    exact_mod_cast h
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => hw i
  have hang := SpectralEntropy.Phase.angle_scale x m hxp hangle
  let ν := residual w θ k₀ p σ
  have hmass := residual_mass w θ hw p hp hs k₀ σ
  have hνfin : IsFiniteMeasure ν := ⟨by
    change residual w θ k₀ p σ Set.univ < ⊤
    rw [hmass]
    exact ENNReal.ofReal_lt_top⟩
  have hhead : b ≤ p := by
    dsimp [b,head]
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => hw j)
  have hmassReal : ν.real Set.univ = 1-b := by
    rw [measureReal_def]
    change (residual w θ k₀ p σ Set.univ).toReal = 1-b
    rw [hmass, ENNReal.toReal_ofReal (by dsimp [b] at *; linarith)]
  have hFin : (∑ i : Fin k₀, w i.val) = b := Fin.sum_univ_eq_sum_range w k₀
  have htotal : (∑ i : Fin k₀, w i.val) + ν.real Set.univ = 1 := by rw [hFin,hmassReal]; ring
  obtain ⟨_,_,h11,_⟩ := SpectralEntropy.Phase.fourier_phase_bounds ν id measurable_id
    hNpos hm hcap (fun i => θ i.val) (fun i => w i.val) (fun i => hw i.val)
    htotal a (fun u hu hT' => by
      rw [show ν = residual w θ k₀ p σ by rfl, moment_split w θ hw p hp hs k₀ σ]
      exact hFourier u hu hT')
  rw [hFin] at h11
  exact SpectralEntropy.Phase.head_excess_bound x a b m N hx1 ha.le (by linarith) hb0 hN hang h11

def lowerError (a p : ℝ) : ℝ :=
  Real.log 6+1+4*p/(p-a)+1+Real.log 2-2*Real.log ((p-a)/2)-2*Real.log ((1-a)/2)+1

theorem lowerError_nonneg (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    0 ≤ lowerError a p := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hQ : 0 ≤ 4*p/(p-a) := div_nonneg (by linarith) (by linarith)
  have hd := Real.log_nonpos (show 0 ≤ (p-a)/2 by linarith) (show (p-a)/2 ≤ 1 by linarith)
  have hh := Real.log_nonpos (show 0 ≤ (1-a)/2 by linarith) (show (1-a)/2 ≤ 1 by linarith)
  unfold lowerError
  linarith

/-- For the exact manuscript choices, the finite theorem now implies its
uniform lower entropy bound. Only explicit large-x inequalities remain,
which the eventual theorem below proves for all sufficiently large T. -/
theorem exact_horizon_weighted_lower (w θ : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsort : Antitone w) (p a : ℝ) (ha : 0 < a) (hap : a < p)
    (hp : p ≤ 1) (hs : HasSum w p)
    (he : Summable (fun i => -(w i * Real.log (w i/p))))
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (T : ℕ) (hT : 2 ≤ T) (hx : 600 ≤ horizonX T) (hxe : Real.exp 1 ≤ horizonX T)
    (hx1 : 2/(3*(p-a)) < horizonX T) (hx2 : 2/(1-a) < horizonX T)
    (hlarge : (17+Real.log 8)/((1-a)/2) ≤ Real.sqrt (Real.sqrt (horizonX T)))
    (hFourier : ∀ u : ℕ, 1 ≤ u → u ≤ T →
        (∑' i, w i * Real.cos ((u:ℝ)*θ i)) + (1-p)*∫ t, Real.cos ((u:ℝ)*t) ∂σ ≤ a) :
    (p-a)*(horizonX T+D (horizonX T))-lowerError a p ≤ hweight w p := by
  let x := horizonX T
  let k₀ := horizonK₀ T
  let m := horizonM T
  let N := horizonN T
  let b := head w k₀
  let δ := (max (a-b) 0+1/x)/(1-b)
  let k := gramExponent N δ
  have hx0 : 0 < x := by linarith
  have hx' : 1 ≤ x := by linarith
  obtain ⟨_,_,hlx,_⟩ := horizon_growth T hT hx hxe
  by_cases hcut : hweight w p ≤ (p-a)*x+(2*(p-a)+1)*Real.log x
  · obtain ⟨hm,hangle,_,_⟩ := horizon_m_bounds T hx
    obtain ⟨hN,_,_⟩ := horizon_N_bounds T hT hx hxe
    obtain ⟨hk₀,_,hk₀log⟩ := horizon_k0_bounds T hT hx hxe
    have hcap : m^k₀*N ≤ T+1 := SpectralEntropy.Phase.box_capacity T m hm
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => hw i
    have hbnd := head_bound_exact w θ hw p a ha hap hp hs σ T hT hx hxe hFourier
    obtain ⟨hr,hα,_,_,_,hβ,_,_⟩ :=
      residual_parameters x a p b hx' ha hap hp hb0 hbnd hx1 hx2
    have hB : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hsx := near_minimum_deficit_bound w hw hsort p a x (Real.log 8)
      ha hap hp hs he k₀ hk₀ hB hlx hk₀log hcut
    obtain ⟨hell1,hell2⟩ := ell_half_log x (a-b) (1-b) ((1-a)/2) (Real.log 8)
      hx' (by linarith) hα (by linarith) hB hsx hlarge
    obtain ⟨_,_,hklog,hratio,hpen⟩ :=
      gram_horizon_estimates T hT hx hxe δ p a b ha hap hr hell1 hell2
    have hfinite := linked_finite_lower w θ hw hsort p a x ha hap hp hs he σ
      T k₀ m N hk₀ hm hcap hx' hN hangle hx1 hx2 hFourier
    have hL : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hQ : 0 ≤ 4*p/(p-a) := div_nonneg (by linarith) (by linarith)
    have hlast := asymptotic_scalar_reduction p a b x (k:ℝ) (N:ℝ) (k₀:ℝ)
      (hweight w p) (Real.log 6) 1 (4*p/(p-a)) ha hap hp hb0 (by linarith) hα hβ
      hx0 hlx hbnd hL (by norm_num) hQ hklog hratio hpen hfinite
    unfold lowerError
    linarith
  · have h := cutoff_excluded (p-a) x (hweight w p) (by linarith) hlx (le_of_not_ge hcut)
    linarith [lowerError_nonneg a p ha hap hp]

/-- A common sufficient threshold exists independently of all weights, phases,
and residual measures; only a,p enter its parameter-dependent part. -/
theorem eventual_thresholds (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      2 ≤ T ∧ 600 ≤ horizonX T ∧ Real.exp 1 ≤ horizonX T ∧
      2/(3*(p-a)) < horizonX T ∧ 2/(1-a) < horizonX T ∧
      (17+Real.log 8)/((1-a)/2) ≤ Real.sqrt (Real.sqrt (horizonX T)) := by
  have hxT : Tendsto horizonX atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let R := (17+Real.log 8)/((1-a)/2)
  have hR : 0 ≤ R := by
    have h : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    exact div_nonneg (by linarith) (by linarith)
  let B := 600 + Real.exp 1 + (2/(3*(p-a))+1) + (2/(1-a)+1) + R^4
  have h1 : 0 < 2/(3*(p-a)) := div_pos (by norm_num) (by linarith)
  have h2 : 0 < 2/(1-a) := div_pos (by norm_num) (by linarith)
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp (hxT.eventually_ge_atTop B)
  refine ⟨max T₁ 2,?_⟩
  intro T hT
  have ht : 2 ≤ T := (le_max_right _ _).trans hT
  have hx := hT₁ T ((le_max_left _ _).trans hT)
  have hBp : 0 ≤ R^4 := by positivity
  have hbase : 600 ≤ horizonX T := by dsimp [B] at hx; linarith [Real.exp_pos 1]
  have hxe : Real.exp 1 ≤ horizonX T := by dsimp [B] at hx; linarith
  have hx1 : 2/(3*(p-a)) < horizonX T := by dsimp [B] at hx; linarith [Real.exp_pos 1]
  have hx2 : 2/(1-a) < horizonX T := by dsimp [B] at hx; linarith [Real.exp_pos 1]
  have hx4 : R^4 ≤ horizonX T := by dsimp [B] at hx; linarith [Real.exp_pos 1]
  have hs : R^2 ≤ Real.sqrt (horizonX T) := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    nlinarith
  have hlarge : R ≤ Real.sqrt (Real.sqrt (horizonX T)) :=
    (Real.le_sqrt hR (Real.sqrt_nonneg _)).mpr hs
  exact ⟨ht,hbase,hxe,hx1,hx2,hlarge⟩

/-- Uniform asymptotic lower bound in the real-phase representation, with a
single horizon threshold and error constant for all admissible measures. -/
theorem uniform_horizon_entropy_lower (a p : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ (w θ : ℕ → ℝ), (∀ i, 0 ≤ w i) → Antitone w → HasSum w p →
      Summable (fun i => -(w i * Real.log (w i/p))) →
      ∀ (σ : Measure ℝ), IsProbabilityMeasure σ →
      (∀ u : ℕ, 1 ≤ u → u ≤ T →
        (∑' i, w i * Real.cos ((u:ℝ)*θ i)) + (1-p)*∫ t, Real.cos ((u:ℝ)*t) ∂σ ≤ a) →
      ((p-a)/p)*(horizonX T+D (horizonX T))-lowerError a p/p ≤ hweight w p/p := by
  obtain ⟨T₀,hT₀⟩ := eventual_thresholds a p ha hap hp
  refine ⟨T₀,?_⟩
  intro T hT w θ hw hsort hs he σ hσ hFourier
  let : IsProbabilityMeasure σ := hσ
  obtain ⟨ht,hx,hxe,hx1,hx2,hlarge⟩ := hT₀ T hT
  have h := exact_horizon_weighted_lower w θ hw hsort p a ha hap hp hs he σ
    T ht hx hxe hx1 hx2 hlarge hFourier
  have hp0 : 0 < p := by linarith
  have hd := div_le_div_of_nonneg_right h hp0.le
  rw [sub_div] at hd
  convert hd using 1
  ring

#print axioms horizon_growth
#print axioms horizon_m_bounds
#print axioms horizon_N_bounds
#print axioms horizon_k0_bounds
#print axioms gram_horizon_estimates
#print axioms head_bound_exact
#print axioms lowerError_nonneg
#print axioms exact_horizon_weighted_lower
#print axioms eventual_thresholds
#print axioms uniform_horizon_entropy_lower

end
end SpectralEntropy.Horizon
