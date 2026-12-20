/- Changed for OAI.NumberTheory.EllipticRank: sparse legality; replay performance. -/
module
import all OAI.NumberTheory.RankCircuits.NSA.RootCount
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.NSA.Scale

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

-- Keep this formula behind an opacity boundary even in a full kernel replay.
-- Definitional equality checks can trigger comparisons with *different*
-- scale indices along the way to a match.
private opaque qBitsSpec :
    {f : ℕ → ℕˢ // ∀ i : ℕ, f i = 2 ^ (idx ^ (i+1))} :=
  ⟨_,fun _ => rfl⟩

/-- Bit length. -/
def Qbits (i : ℕ) : ℕˢ := qBitsSpec.val i

private theorem Qbits_def (i : ℕ) : Qbits i = 2 ^ (idx ^ (i+1)) :=
  qBitsSpec.property i

@[expose] def QN (i : ℕ) : ℕˢ := 2 ^ Qbits i
@[expose] def Q (i : ℕ) : ℝˢ := QN i


private theorem much_of_pow {x y : ℝˢ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, x ^ n < y) : 1 ≺ₐ[x] y := by
  rintro ⟨n,hn⟩
  rw [abs_one, mul_one, abs_of_pos (show 0 < x by trop), max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)

private theorem nat_bdd (n : ℕ) : (n : ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n ih => rw [Nat.cast_succ]; trop

theorem hexp_fast (x : ℝˢ) (hx : 0 < x) (hl : 1 ≺ x) : 1 ≺ₐ[x] hexp x := by
  apply much_of_pow (by trop)
  intro n
  have h : x ^ n * x ≤ ((n+1).factorial : ℝˢ) * hexp x := by
    standardize with hx
    rw [← pow_succ]
    exact (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp x hx.le _)
  have pos : 0 < x ^ n := pow_pos hx _
  have pp : 0 < hexp x := by standardize; exact Real.exp_pos _
  trop [nat_bdd (n+1).factorial]

theorem hexp_gap (x y : ℝˢ) (hx : 2 ≤ hexp x) (hy : 0 < y) (h : x ≺ y) :
    1 ≺ₐ[hexp x] hexp y := by
  apply much_of_pow hx
  intro n
  have h : (n : ℝˢ) * x < y := by trop [nat_bdd n]
  standardize with h
  rwa [← Real.exp_nat_mul, Real.exp_lt_exp]


theorem hlog_two : 1/2 ≤ hlog 2 ∧ hlog 2 ≤ 1 := by
  standardize
  constructor
  · exact (by norm_num : (1 : ℝ)/2 ≤ 1-2⁻¹).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  · exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

private theorem idx_big : 0 < (idx : ℝˢ) ∧ 1 ≺ (idx : ℝˢ) := by
  have aux (n : ℕ) : (2 : ℝˢ) ^ n < idx := by
    have h := std_lt_idx (2 ^ n)
    standardize with h
    exact_mod_cast h
  exact ⟨by trop [aux 0], much_of_pow le_rfl aux⟩

private def X (i : ℕ) : ℝˢ := (idx : ℝˢ) ^ (i + 1)

private theorem X_est (i : ℕ) :
    (idx : ℝˢ) ≤ X i ∧ X i ≼ₐ[(idx : ℝˢ)] 1 := by
  unfold X
  have h := idx_big
  constructor
  · exact le_self_pow₀ (by trop) (Nat.succ_ne_zero _)
  · refine ⟨i+1, ?_⟩
    rw [abs_one, mul_one, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _

private theorem X_gap {i j : ℕ} (h : i < j) : X i ≺ X j := by
  have hh : X i * (idx : ℝˢ) ≤ X j := by
    unfold X
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by trop [idx_big]) (by omega)
  trop [idx_big, X_est i]

private theorem X_exp (i : ℕ) :
    hexp (X i * hlog 2) = Qbits i := by
  rw [X, Qbits_def]
  standardize
  rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

private theorem lift_fast (x y : ℝˢ) (hx : 0 < x) (hx' : 1 ≺ x)
    (h : hexp (x * hlog 2) = y) : 0 < y ∧ 1 ≺ₐ[x] y := by
  subst y
  refine ⟨by standardize; exact Real.exp_pos _, ?_⟩
  trop [hlog_two, hexp_fast (x * hlog 2) (by trop [hlog_two]) (by trop [hlog_two])]

private theorem bits_est (i : ℕ) :
    0 < (Qbits i : ℝˢ) ∧ 1 ≺ₐ[(idx : ℝˢ)] (Qbits i : ℝˢ) := by
  have h := idx_big
  have g := X_est i
  trop [lift_fast (X i) _ (by trop) (by trop) (X_exp i)]

private theorem bits_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[(Qbits i : ℝˢ)] (Qbits j : ℝˢ) := by
  rw [← X_exp, ← X_exp]
  apply hexp_gap
  · rw [X_exp]; trop [bits_est i]
  · trop [idx_big, X_est j, hlog_two]
  · trop [X_gap h, hlog_two]

theorem Q_exp (i : ℕ) :
    hexp ((Qbits i : ℝˢ) * hlog 2) = Q i := by
  unfold Q QN
  standardize
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

private theorem bits_Q (i j : ℕ) : 0 < Q j ∧ 1 ≺ₐ[(Qbits i : ℝˢ)] Q j := by
  have g := bits_est j
  refine ⟨(lift_fast _ _ g.1 (by trop) (Q_exp j)).1, ?_⟩
  rw [← X_exp, ← Q_exp]
  apply hexp_gap
  · rw [X_exp]; trop [bits_est i]
  · trop [hlog_two]
  · trop [hlog_two, X_est i]

@[trop_trigger Q]
theorem Q_large (i : ℕ) : 0 < Q i ∧ 1 ≺ Q i := by trop [bits_Q i i]

theorem Q_pos (i : ℕ) : 0 < Q i := (Q_large i).1

theorem Q_gap {i j : ℕ} (h : i < j) : 1 ≺ₐ[Q i] Q j := by
  rw [← Q_exp, ← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; trop
  · trop [bits_est j, hlog_two]
  · trop [bits_gap h, hlog_two]

theorem hlog_Q (i : ℕ) : hlog (Q i) = (Qbits i : ℝˢ) * hlog 2 := by
  rw [← Q_exp]; standardize; exact Real.log_exp _

@[trop_trigger NSA.hlog]
theorem logQ_large (i : ℕ) :
    0 < hlog (Q i) ∧ 1 ≺ hlog (Q i) ∧ 1 ≺ₐ[hlog (Q i)] Q 0 := by
  rw [hlog_Q]; trop [hlog_two, bits_est i, bits_Q i 0]

theorem logQ_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[hlog (Q i)] hlog (Q j) := by
  rw [hlog_Q, hlog_Q]; trop [bits_gap h, hlog_two]

@[trop_trigger NSA.hnatCast]
theorem QN_cast (i : ℕ) : (QN i : ℝˢ) = Q i := rfl

@[trop_trigger NSA.hnatCast]
theorem Qbits_cmp (i : ℕ) :
    hlog (Q i) ≤ (Qbits i : ℝˢ) ∧ (Qbits i : ℝˢ) ≤ 2 * hlog (Q i) := by
  rw [hlog_Q]
  have g : 0 ≤ (Qbits i : ℝˢ) := (bits_est i).1.le
  constructor
  · simpa using mul_le_mul_of_nonneg_left hlog_two.2 g
  · rw [← div_le_iff₀' (by norm_num : (0 : ℝˢ) < 2), ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hlog_two.1 g

theorem QN_pos (i : ℕ) : 0 < QN i := by
  exact_mod_cast (show (0 : ℝˢ) < QN i from Q_pos i)

theorem Q_strictMono : StrictMono Q := by intro _ _ h; trop [Q_gap h]

theorem QN_strictMono : StrictMono QN := by
  intro i j h
  exact_mod_cast (show (QN i : ℝˢ) < QN j from Q_strictMono h)


/-- log of the (real, pre-rounding) horizon. -/
@[expose] def logHorizonCore : ℝˢ :=
  hexp ((57/100000) * hlog (Q 510000000))

theorem logHorizonCore_pos : 0 < logHorizonCore := by
  unfold logHorizonCore; standardize; exact Real.exp_pos _

theorem toLogHorizonCore {i : ℕ} (h : i < 510000000) :
    1 ≺ₐ[Q i] logHorizonCore := by
  have e : hexp (hlog (Q i)) = Q i := by
    have p := Q_pos i
    standardize with p; exact Real.exp_log p
  unfold logHorizonCore
  rw [← e]
  apply hexp_gap
  · rw [e]; trop
  · trop
  · trop [logQ_gap h]

private theorem Q_below_real (i : ℕ) : 1 ≺ₐ[Q i] hexp logHorizonCore := by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; trop
  · exact logHorizonCore_pos
  · rw [← hlog_Q]
    trop [toLogHorizonCore (i := 0) (by decide)]

theorem horizonN_formula : horizonN = hnceil (hexp logHorizonCore) := by
  have p : 0 < hexp logHorizonCore := by standardize; exact Real.exp_pos _
  have b : (idx : ℝˢ) ≤ hexp logHorizonCore := by
    trop [Q_below_real 0,idx_big,bits_est 0,bits_Q 0 0]
  have m : idx ≤ hnceil (hexp logHorizonCore) := by
    standardize with b; exact Nat.cast_le.mp (b.trans (Nat.le_ceil _))
  unfold horizonN logHorizonCore at *
  generalize hi : (510000000 : ℕ) = i at *
  unfold Q QN at *
  simp only [Qbits_def] at *
  standardize with m
  subst i
  exact max_eq_right m

theorem horizonH_bounds :
    hexp logHorizonCore ≤ horizonH ∧ horizonH ≤ hexp logHorizonCore + 1 := by
  rw [horizonH, horizonN_formula]
  standardize; exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le⟩

theorem Q_below (i : ℕ) : BelowHorizon (Q i) := by
  have p : 0 < hexp logHorizonCore := by standardize; exact Real.exp_pos _
  trop [Q_below_real i,horizonH_bounds]

@[expose] def QS (i : ℕ) : Scale := .of (Q i) (Q_below i)

@[trop_trigger Scale.v]
theorem QS_cmp (i : ℕ) :
    ((QS i).v ≼ₐ[Q i] 1) ∧ (Q i ≼ₐ[(QS i).v] 1) :=
  Scale.v_of _ _

theorem QS_strictMono : StrictMono QS := by
  intro i j h
  rw [Scale.lt_def]
  trop [Q_gap h]

-- examples
example : (0 : ℝˢ) < QN 12 := by trop
example : (0 : ℝˢ) < Qbits 12 := by trop

theorem QN_pow_two (i : ℕ) : QN i = 2 ^ Qbits i := rfl
theorem Q_pow_two (i : ℕ) : Q i = 2 ^ Qbits i := by
  unfold Q QN
  standardize
  norm_cast

theorem Qbits_pos (i : ℕ) : 0 < Qbits i := by
  exact_mod_cast (bits_est i).1

theorem Qbits_strictMono : StrictMono Qbits := by
  intro i j h
  exact_mod_cast (show (Qbits i : ℝˢ) < Qbits j by trop [bits_gap h])

theorem QN_dvd {i j : ℕ} (h : i ≤ j) : QN i ∣ QN j := by
  have hh := Qbits_strictMono.monotone h
  unfold QN
  standardize with hh
  exact pow_dvd_pow _ hh


-- Compare Q and log Q at closed numeric indices in trop.
@[expose] def chainLog (i : ℕ) := hlog (Q i)
@[trop_trigger NSA.hlog]
theorem chainLog_def (i : ℕ) : hlog (Q i) = chainLog i := rfl

attribute [trop_nat_chain Q] Q_gap
@[trop_nat_chain chainLog]
theorem chainLog_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[chainLog i] chainLog j := logQ_gap h

example : (QS 1).Tiny (Q (10^8))⁻¹ ∧ 1 ≺ₐ[hlog (Q 3)] (Qbits (1+3) : ℝˢ) := by trop
example : Q (2+2) = Q 4 := by trop

end OAI.NumberTheory.RankCircuits.ScaleSeq
