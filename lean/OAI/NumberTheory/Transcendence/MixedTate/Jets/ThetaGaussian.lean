module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Reduction
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import Mathlib.Analysis.PSeries

/-!
# Gaussian estimates and uniform sampling of theta

`Control` imposes a lower bound on Y; `Control.decay` quantifies the growth
of theta constants.

For uniform Y lower bound, samples at a *fixed finite level* and
given τ suffice to bound individual lattice coefficients of theta,
and similarly after differentiation; see `readable_exists`. Indeed
consider any quadratic times the Gaussian and take a coefficient
of largest norm. Another lattice index in the same coset modulo 4
has coefficient smaller, with Gaussian decay in the difference:
use interpolation at quartile points on the segment joining them.
Thus for sufficiently high level, a finite Fourier average detecting
the largest coefficient has a controlled tail.

This gives nonvanishing and detects all infinitesimal period variations
(`readable.large`, `readable.detect`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

lemma summable_int : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have h := Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
  refine h.of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [Real.norm_of_nonneg (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

abbrev ZVec (g : ℕ) := Fin g → ℤ

def cost (a : Fin g → ℝ) (n : ZVec g) : ℝ :=
  (∏ i, (2 + 2 * a i ^ 2)) * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹

lemma cost_nonneg (a : Fin g → ℝ) (n : ZVec g) : 0 ≤ cost a n := by unfold cost; positivity

lemma summable_cost (a : Fin g → ℝ) : Summable (cost a) :=
  (summable_fin_prod summable_int (fun _ => by positivity) g).mul_left _

private lemma bound_coord {K : ℝ} (hK : 1 ≤ K) (n a : ℝ) :
    Real.exp (-((n + a)^2 / K)) ≤ K * (2 + 2 * a^2) * (1 + n^2)⁻¹ := by
  rw [Real.exp_neg, ← one_div, ← div_eq_mul_inv]
  field_simp

  have h : (n + a)^2 + K ≤ K * Real.exp ((n + a)^2 / K) := by
    rw [← div_le_iff₀' (by positivity : 0 < K), add_div, div_self (by positivity)]
    exact Real.add_one_le_exp _
  nlinarith [sq_nonneg (n + 2*a), sq_nonneg (n+a)]

lemma bound_exp {K : ℝ} (hK : 1 ≤ K) (a : Fin g → ℝ) (n : ZVec g) {r : ℝ}
    (h : let u := iv ℝ n + a; u ⬝ᵥ u ≤ K * r) :
    Real.exp (-r) ≤ K^g * cost a n := by
  calc
    _ ≤ Real.exp (-((iv ℝ n + a) ⬝ᵥ (iv ℝ n + a) / K)) :=
      Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀' (by positivity)).mpr h))
    _ ≤ ∏ i, (K * (2 + 2 * a i ^ 2) * (1 + (n i : ℝ) ^ 2)⁻¹) := by
      rw [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (by intros; positivity) (fun i _ => by
        rw [← sq]; exact bound_coord hK ..)
    _ = _ := by simp [Finset.prod_mul_distrib, cost, mul_assoc]

def xchar (a : TChar g) : Fin g → ℝ := fun i => a.1 i

lemma norm_term (τ : Mat g) (a : TChar g) (n : ZVec g) :
    ‖θterm (fun i => a.1 i) (fun i => a.2 i) τ 0 n‖ =
      Real.exp (- (Real.pi * qv (Y τ) (iv ℝ n + xchar a))) := by
  have h : Complex.im ∘ (fun i => (a.2 i : ℂ)) = 0 := by ext; simp
  unfold θterm
  rw [zero_add, show (fun i => (n i : ℂ)) + (fun i => (a.1 i : ℂ)) =
      Complex.ofReal ∘ (iv ℝ n + xchar a) by ext; simp [iv, xchar], norm_θexp_real, h]
  simp [qv]

structure Control (K : ℝ) (τ : Mat g) : Prop where
  siegel : IsSiegel τ
  le : 1 ≤ K
  bound (x) : x ⬝ᵥ x ≤ K * qv (Y τ) x

variable {K : ℝ} {τ : Mat g}

lemma qvY_nonneg (h : IsSiegel τ) (x) : 0 ≤ qv (Y τ) x := qv_nonneg h.2.posSemidef _

def charCost (a : TChar g) : ℝ := ∑' n, cost (xchar a) n

lemma charCost_nonneg (a : TChar g) : 0 ≤ charCost a := tsum_nonneg (cost_nonneg _)

lemma Control.decay (hc : Control K τ) (a : TChar g) (r : ℝ)
    (hr : ∀ n, r ≤ qv (Y τ) (iv ℝ n + xchar a)) :
    ‖θ₀ a τ‖ ≤ K^g * charCost a * Real.exp (-r) := by
  rw [charCost, ← tsum_mul_left, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (hc.siegel.summable ..).norm).trans ?_
  refine ((hc.siegel.summable ..).norm.tsum_le_tsum (fun n => ?_) (((summable_cost _).mul_left _).mul_right _))
  rw [norm_term]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound_exp hc.le _ _ (hc.bound _)) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi, hr n, qvY_nonneg hc.siegel (iv ℝ n + xchar a)])

lemma Control.bounded (hc : Control K τ) (a : TChar g) : ‖θ₀ a τ‖ ≤ K^g * charCost a := by
  simpa using hc.decay a 0 fun _ => qvY_nonneg hc.siegel _

lemma cauchy (h : IsSiegel τ) (x y) :
    (x ⬝ᵥ y)^2 ≤ qv (Y τ) x * qv (Y τ)⁻¹ y := by
  have hm : Y τ *ᵥ ((Y τ)⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h.det_unit, one_mulVec]
  have hp : (Y τ)⁻¹ *ᵥ y ⬝ᵥ Y τ *ᵥ x = x ⬝ᵥ y := by
    rw [dotProduct_comm, pull_dot, h.Y_symm.eq, hm]
  have : discrim (qv (Y τ) x) (2 * (x ⬝ᵥ y)) (qv (Y τ)⁻¹ y) ≤ 0 := by
    apply discrim_le_zero
    intro t
    refine (qvY_nonneg h (t • x + (Y τ)⁻¹ *ᵥ y)).trans_eq ?_
    simp [qv, mulVec_add, hm, mulVec_smul, hp, dotProduct_comm y]
    ring
  unfold discrim at this
  linarith

lemma control_inv (h : IsSiegel τ) (b : ℝ) (hb : 0 ≤ b) (hi : ‖(Y τ)⁻¹‖ ≤ b) :
    Control (1 + g * b) τ := by
  refine ⟨h, by simpa using mul_nonneg (Nat.cast_nonneg g) hb, fun x => ?_⟩
  have (i : Fin g) : x i * x i ≤ qv (Y τ) x * b := by
    have hc := cauchy h x (Pi.single i 1)
    rw [dotProduct_single, qv_single, one_pow, one_mul, mul_one, sq] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (qvY_nonneg h _))
    exact (le_abs_self _).trans ((norm_entry_le_entrywise_sup_norm _).trans hi)
  refine (Finset.sum_le_sum (fun i _ => this i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [qvY_nonneg h x]

lemma exists_control (h : IsSiegel τ) : ∃ K, Control K τ :=
  ⟨_, control_inv h _ (norm_nonneg _) le_rfl⟩

section
variable [BasisBounds.{0}]

def redK (g : ℕ) : ℝ := 1 + g * redBound g

lemma redK_ge (g : ℕ) : 1 ≤ redK g := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) <|
  zero_le_one.trans (one_le_redBound g))

lemma reduced_control (h : Reduced τ) : Control (redK g) τ :=
  control_inv h.siegel _ (zero_le_one.trans (one_le_redBound g)) h.invBound

end

/-! ## Interpolating a quadratic-modulated Gaussian

Coefficient sequence of a theta function minus an infinitesimal variation
(up to signs and scalars). Includes plain theta by putting v = 0.
-/

abbrev ZC (g : ℕ) := Fin g → ℂ

def mode (v : PairSpace g) (s : ℂ) (n : ZVec g) : ℂ :=
  θmode (iv ℂ n) v - s

def gain (τ : Mat g) (z : ZC g) (n : ZVec g) : ℝ :=
  -Real.pi * (qv (Y τ) (iv ℝ n) + 2 * (iv ℝ n ⬝ᵥ (Complex.im ∘ z)))

def cf (τ : Mat g) (z : ZC g) (v : PairSpace g) (s : ℂ) (n : ZVec g) : ℂ :=
  θterm 0 0 τ z n * mode v s n

lemma mode_interp (v : PairSpace g) (s : ℂ) (n d : ZVec g) :
    mode v s n = 3 * mode v s (n+d) - 3 * mode v s (n+d+d) + mode v s (n+d+d+d) := by
  have e (x) : θmode x v = Real.pi * Complex.I * (x ⬝ᵥ v.1 *ᵥ x + 2 * (x ⬝ᵥ v.2)) := rfl
  simp only [mode, e, iv_add, mulVec_add, add_dotProduct, dotProduct_add]
  ring

lemma norm_cf (τ : Mat g) (z : ZC g) (v : PairSpace g) (s : ℂ) (n) :
    ‖cf τ z v s n‖ = Real.exp (gain τ z n) * ‖mode v s n‖ := by
  rw [cf, norm_mul, θterm, add_zero, add_zero,
    show (fun i => (n i : ℂ)) = Complex.ofReal ∘ iv ℝ n by ext; simp [iv], norm_θexp_real]
  rfl

private lemma gain_quad (τ : Mat g) (z : ZC g) (n d) :
    2 * gain τ z (n+d) = gain τ z n + gain τ z (n+d+d) + 2 * Real.pi * qv (Y τ) (iv ℝ d) := by
  simp only [gain, iv_add, qv, mulVec_add, add_dotProduct, dotProduct_add]
  ring

lemma gain_high (h : IsSiegel τ) {z n d} (he : gain τ z n ≤ gain τ z (n+d+d+d+d)) :
    let B := gain τ z n + qv (Y τ) (iv ℝ d)
    B ≤ gain τ z (n+d) ∧ B ≤ gain τ z (n+d+d) ∧ B ≤ gain τ z (n+d+d+d) := by
  have hq := qvY_nonneg h (iv ℝ d)
  have hπ := mul_le_mul_of_nonneg_right Real.two_le_pi hq
  have h1 := gain_quad τ z n d
  have h2 := gain_quad τ z (n+d) d
  have h3 := gain_quad τ z (n+d+d) d
  exact ⟨by linarith, by linarith, by linarith⟩

lemma cf_interp (hc : Control K τ) {z v s C} (hC : ∀ n, ‖cf τ z v s n‖ ≤ C)
    {n d} (he : gain τ z n ≤ gain τ z (n+d+d+d+d)) :
    ‖cf τ z v s n‖ ≤ Real.exp (-(qv (Y τ) (iv ℝ d))) * (7 * C) := by
  let B := gain τ z n + qv (Y τ) (iv ℝ d)
  let A := C / Real.exp B
  have hA (m) (hm : B ≤ gain τ z m) : ‖mode v s m‖ ≤ A := by
    apply (le_div_iff₀' (Real.exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) (norm_nonneg _)).trans
      ((norm_cf ..).symm.le.trans (hC m))
  obtain ⟨h1,h2,h3⟩ := gain_high hc.siegel he
  have hm : ‖mode v s n‖ ≤ 7 * A := by
    rw [mode_interp v s n d]
    refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (hA _ h3)).trans ?_)
    rw [norm_mul, norm_mul]
    norm_num
    linarith [hA _ h1, hA _ h2]
  rw [norm_cf]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_neg]
  unfold A B
  rw [Real.exp_add]
  field_simp

/-- Universal summable majorant for the tail, as a function of
displacement from the leading coefficient. -/
def tail (K : ℝ) (n : ZVec g) : ℝ := (16*K)^g * cost 0 n * 7

lemma summable_tail (K : ℝ) (g : ℕ) : Summable (tail (g := g) K) :=
  ((summable_cost 0).mul_left _).mul_right _

lemma tail_nonneg (hK : 1 ≤ K) (n : ZVec g) : 0 ≤ tail K n :=
  mul_nonneg (mul_nonneg (by positivity) (cost_nonneg ..)) (by norm_num)

lemma cf_tail (hc : Control K τ) {z v s m}
    (hC : ∀ n, ‖cf τ z v s n‖ ≤ ‖cf τ z v s m‖) (n d) (he : n = m+d+d+d+d) :
    ‖cf τ z v s n‖ ≤ tail K (n-m) * ‖cf τ z v s m‖ := by
  let C := ‖cf τ z v s m‖
  have h : ‖cf τ z v s n‖ ≤ Real.exp (-(qv (Y τ) (iv ℝ d))) * (7 * C) := by
    rcases le_total (gain τ z m) (gain τ z n) with h|h
    · exact (hC n).trans (cf_interp hc hC (he ▸ h))
    · have hn : gain τ z n ≤ gain τ z (n + -d + -d + -d + -d) := by
        rwa [show n + -d + -d + -d + -d = m by rw [he]; abel]
      simpa [iv_neg, qv, mulVec_neg] using cf_interp hc hC hn
  rw [tail, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by unfold C; positivity))
  apply bound_exp (by linarith [hc.le])
  dsimp
  rw [add_zero, show iv ℝ (n-m) = (4:ℝ) • iv ℝ d by ext; simp [iv, he]; ring]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith [hc.bound (iv ℝ d)]

/-! ## Finite Fourier projection -/

abbrev Sample (g N : ℕ) := Fin g → ZMod N
variable {N : ℕ}

def offset (b : Sample g N) (i : Fin g) : ℚ := (b i).val / (N : ℚ)

section
variable [NeZero N]

private def psi (n : ZVec g) : AddChar (Sample g N) ℂ where
  toFun b := ZMod.stdAddChar (iv (ZMod N) n ⬝ᵥ b)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, AddChar.map_add_eq_mul]

private lemma psi_eq (n : ZVec g) (b : Sample g N) : θfreq n (offset b) = psi n b := by
  change _ = ZMod.stdAddChar _
  let k : ℤ := n ⬝ᵥ (fun i => ((b i).val : ℤ))
  rw [show iv (ZMod N) n ⬝ᵥ b = (k : ZMod N) by simp [k, dotProduct, iv], ZMod.stdAddChar_coe]
  unfold θfreq phase offset
  dsimp only [k, dotProduct]
  push_cast
  simp only [← mul_div_assoc, ← Finset.sum_div]

private lemma psi_add (n m : ZVec g) (b : Sample g N) :
    psi (n+m) b = psi n b * psi m b := by
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ * ZMod.stdAddChar _
  rw [iv_add, add_dotProduct, AddChar.map_add_eq_mul]

private lemma psi_ne (n : ZVec g) (h : iv (ZMod N) n ≠ 0) : psi (N := N) n ≠ 1 := by
  intro he
  apply h
  ext i
  have hai := DFunLike.congr_fun he (Pi.single i 1)
  change ZMod.stdAddChar (iv (ZMod N) n ⬝ᵥ Pi.single i 1) = 1 at hai
  apply ZMod.injective_stdAddChar
  simpa using hai

def clip (N : ℕ) (f : ZVec g → ℂ) (n : ZVec g) : ℂ :=
  if iv (ZMod N) n = 0 then f n else 0

lemma projection {c : ZVec g → ℂ} {f : Sample g N → ℂ}
    (h : ∀ b, HasSum (fun n => c n * θfreq n (offset b)) (f b))
    (B : ℝ) (hB : ∀ b, ‖f b‖ ≤ B) (m : ZVec g) :
    ∃ a, HasSum (clip N (fun n => c (n+m))) a ∧ ‖a‖ ≤ B := by
  have hrot (b) : HasSum (fun n => c (n+m) * psi n b) (f b / psi m b) := by
    refine (((Equiv.addRight m).hasSum_iff.mpr (h b)).div_const (psi m b)).congr_fun ?_
    intro n
    apply (eq_div_iff (norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero))).mpr
    change _ = c (n+m) * θfreq (n+m) _
    rw [psi_eq, psi_add, mul_assoc]
  let D := Fintype.card (Sample g N)
  have hDp : 0 < D := Fintype.card_pos
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast hDp.ne'
  refine ⟨_, ((hasSum_sum (s := Finset.univ) (fun b _ => hrot b)).div_const (D : ℂ)).congr_fun
    (fun n => ?_), ?_⟩
  swap
  · rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀' (by positivity : (0 : ℝ) < D)).mpr
    rw [show (D : ℝ) * B = ∑ _ : Sample g N, B by simp [D]]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_div, AddChar.norm_apply, div_one]
    exact hB b
  · rw [clip, ← Finset.mul_sum]
    split_ifs with hn
    · have he (b : Sample g N) : psi n b = 1 := by
        change ZMod.stdAddChar _ = _
        simp [hn]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact (mul_div_cancel_right₀ _ hD).symm
    · rw [AddChar.sum_eq_zero_of_ne_one (psi_ne n hn), mul_zero, zero_div]

end

def readable (g N : ℕ) (K : ℝ) : Prop :=
  ∀ {τ : Mat g}, Control K τ → ∀ {z v s} {f : Sample g N → ℂ},
    (∀ b, HasSum (fun n => cf τ z v s n * θfreq n (offset b)) (f b)) →
    ∀ B, (∀ b, ‖f b‖ ≤ B) → ∀ n, ‖cf τ z v s n‖ ≤ 2 * B

lemma readable_exists (g : ℕ) (hK : 1 ≤ K) : ∃ N ≠ 0, readable g N K := by
  have ht := tendsto_tsum_compl_atTop_zero (tail (g := g) K)
  obtain ⟨S,hS,h0⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (eventually_ge_atTop ({0} : Finset (ZVec g)))).exists
  let A := S.sup (fun n => Finset.univ.sup (fun i => (n i).natAbs))
  let N := 4 * (A+1)
  have hN : A < N := by unfold N; omega
  have : NeZero N := ⟨by omega⟩
  have sep (n) (hn : n ∈ S) (he : iv (ZMod N) n = 0) : n = 0 := by
    ext i
    have hi : (n i).natAbs ≤ A :=
      (Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ i)).trans (Finset.le_sup
        (f := fun n => Finset.univ.sup (fun i => (n i).natAbs)) hn)
    have hd : (N : ℤ) ∣ n i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun he i)
    have he' : N ∣ (n i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    exact (hi.trans_lt hN).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) he')
  refine ⟨N, NeZero.ne _, ?_⟩
  intro τ hc z v s f hf B hb p
  let c := cf τ z v s
  have hs : Summable (fun n => ‖c n‖) := (hf 0).summable.norm.congr fun n => by
    simp [θfreq, c]
  by_cases hp : ‖c p‖ ≤ 0
  · exact hp.trans (by have := (norm_nonneg _).trans (hb 0); positivity)
  have hfin : {n | ¬ ‖c n‖ < ‖c p‖}.Finite :=
    hs.tendsto_cofinite_zero (gt_mem_nhds (lt_of_not_ge hp))
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image _ (fun n => ‖c n‖) hfin ⟨p,lt_irrefl _⟩
  have hC (n) : ‖c n‖ ≤ ‖c m‖ :=
    (lt_or_ge ‖c n‖ ‖c p‖).elim (fun h => h.le.trans (not_lt.mp hm))
      (fun h => hmax n (not_lt.mpr h))
  obtain ⟨a,ha,ha'⟩ := projection hf B hb m
  let f' := clip N (fun n => c (n+m))
  change HasSum f' a at ha
  have hsum : ∑ n ∈ S, f' n = c m := by
    rw [Finset.sum_eq_single_of_mem 0 (h0 (Finset.mem_singleton_self _))]
    · simp [f', clip]
    · intro n hn hne
      exact ite_eq_right (fun he => hne (sep _ hn he))
  have he := ha.summable.sum_add_tsum_compl (s := S)
  rw [hsum, ha.tsum_eq] at he
  have hbnd (n) : ‖f' n‖ ≤ tail K n * ‖c m‖ := by
    rw [show f' = clip N (fun n => c (n+m)) from rfl, clip]
    split_ifs with hn
    · have hd (i) : (4 : ℤ) ∣ n i := by
        refine dvd_trans ?_ ((ZMod.intCast_zmod_eq_zero_iff_dvd (n i) N).mp (congrFun hn i))
        simp [N]
      choose d hd using hd
      have he : n + m = m+d+d+d+d := by ext i; simp [hd]; ring
      simpa using cf_tail hc hC _ _ he
    · rw [norm_zero]
      exact mul_nonneg (tail_nonneg hK n) (norm_nonneg _)
  suffices ‖c m‖ ≤ B + (1/2) * ‖c m‖ from (hC p).trans (by linarith)
  nth_rw 1 [eq_sub_of_add_eq he]
  refine (norm_sub_le ..).trans (add_le_add ha' ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS.le (norm_nonneg _))
  rw [← tsum_mul_right]
  have hf' := (ha.summable.subtype (fun n => n ∉ S)).norm
  exact (norm_tsum_le_tsum_norm hf').trans (hf'.tsum_le_tsum (fun n => hbnd _)
    (((summable_tail K g).subtype _).mul_right _))

lemma readable.large (hN : readable g N K) (h : Control K τ) (z) :
    ∃ b : Sample g N, 1/4 ≤ ‖θχ (0, offset b) τ z‖ := by
  have hs (b : Sample g N) : HasSum (fun n => cf τ z 0 (-1) n * θfreq n (offset b))
      (θχ (0, offset b) τ z) := by
    simpa [cf, mode] using h.siegel.hasSum_theta_tangent z 0 (-1) (offset b)
  by_contra! he
  have := hN h hs (1/4) (fun b => (he b).le) 0
  simp [norm_cf, gain, mode] at this
  linarith

lemma readable.detect (hN : readable g N K) (h : Control K τ)
    {v : Mat g} (hv : v.IsSymm) (s : ℂ)
    (hs : ∀ b : Sample g N, fderiv ℂ (θ₀ (0, offset b)) τ v = s * θ₀ (0, offset b) τ) : v = 0 := by
  have ht (b : Sample g N) : HasSum (fun n => cf τ 0 (v,0) s n * θfreq n (offset b)) 0 := by
    have he := h.siegel.hasSum_theta_tangent 0 (v,0) s (offset b)
    let χ : TChar g := (0, offset b)
    have hd := ((h.siegel.analyticAt_θχ_uncurry χ 0).differentiableAt.hasFDerivAt.comp (f := fun x => (x,0)) τ
      ((hasFDerivAt_id (𝕜 := ℂ) τ).prodMk (hasFDerivAt_const 0 τ)))
    have heq : fderiv ℂ (θ₀ χ) τ v = fderiv ℂ (Function.uncurry (θχ χ)) (τ,0) (v,0) :=
      DFunLike.congr_fun hd.fderiv v
    rw [← heq, hs b] at he
    simp [θ₀] at he
    exact he
  apply congrArg Prod.fst (theta_modes_detect (v,0) hv s ?_)
  intro n
  have := hN h (f := fun _ => 0) ht 0 (by simp) n
  rw [mul_zero, norm_le_zero_iff, cf, mul_eq_zero, or_iff_right (θterm_ne_zero _ _ _ _ _), mode, sub_eq_zero] at this
  exact this

end OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace
