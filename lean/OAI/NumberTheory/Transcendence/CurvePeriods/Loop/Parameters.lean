module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Arc
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost

/-!
# Schedule for the loop gate

The arc property will supply a rectangular sandwich matrix to be turned
into a square loop gate. Here we set parameters and check all the margins
we'll need in this construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {L : ℕ}

/-- Arc localization rate (paper's cutoff and accuracy parameters are
batched into this one). -/
def rate (L : ℕ) : ℕ := 2 ^ (1000 * R L)

/-- Resulting cap on move sizes. -/
def cap (L c : ℕ) : ℕ := rate L ^ c

/-- Intermediate logarithmic budget. -/
def fee (p : Pace L) : ℝ := lam L ^ 8 * p.N

/-- Jet terms at this slice retained exactly up to this length.
We'll still have a full jet by tuning all higher coefficients. -/
def retain (p : Pace L) (i : Samples L) : ℕ := ⌈lam L ^ 10 * p.w i⌉₊

/-- Degree (and log-size) parameter for the arc test polynomial. -/
def probe (p : Pace L) : ℕ := ⌈p.light⌉₊

theorem probe_pos (p : Pace L) : 1 ≤ probe p := Nat.ceil_pos.mpr p.light_pos

theorem retain_pos (p : Pace L) (i) : 0 < retain p i :=
  Nat.ceil_pos.mpr (mul_pos (pow_pos (lam_pos L) _) (by exact_mod_cast p.w_pos i))

theorem cap_eq (L c : ℕ) : cap L c = 2 ^ (1000 * c * R L) := by
  rw [cap, rate, ← pow_mul, mul_right_comm]

theorem cap_pos (L c : ℕ) : 1 ≤ cap L c := by rw [cap_eq]; exact pow_pos (by decide : 0 < (2:ℕ)) _

structure SmallClock {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
    (k : Clock I C Y) (d : ℕ) : Prop where
  order : k.order ≤ d
  card : (Fintype.card k.Idx : ℝ) ≤ exp d
  norm :
    Fintype.card k.Idx * (max 1 (Fintype.card Y : ℝ)) ^ k.order ≤ exp d

/-- Parameters for tuning the endpoint jets of the sandwich.
`c` is the fixed arc constant; `q` allows for height losses at
individual embeddings. -/
structure JetPlan (p : Pace L) (Y : Type) [Fintype Y] (c : ℕ) (q : ℝ) : Prop where
  clock : SmallClock (aMask p Y) (probe p)
  slots :
    (Fintype.card (aMask p Y).Idx : ℝ) * (c * M p) ≤ exp (M p)
  c_ok : 2 ≤ c
  q_ok : 0 ≤ q
  loglog :
    probe p + (probe p : ℝ) + c * M p +
      (probe p * (q+2) + (q+2) * (c * M p)) ≤ fee p
  exact_cost :
    (∑ i, (aMask p Y).total i * ((c : ℝ) * retain p i + 1)) ≤ fee p
  order (i) : c * M p / retain p i ≤ allowance p i
  cm_ok : (c : ℝ) * M p ≤ fee p
  m_ok : (M p : ℝ) ≤ fee p
  m_pos : 1 ≤ M p

/-- Parameters sufficient also for the scalar sandwich and low rank tuning. -/
structure Schedule (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V c : ℕ) [NeZero V] (q : ℝ) : Prop extends JetPlan p Y c q where
  fast_enough : 2 ≤ rate L
  rank : (2:ℝ) / rate L ≤ exp (-200 * R L)
  probe_ok : (V * rate L)^c * probe p ≤ M p
  arc_cost : (c : ℝ) * M p * Real.log V + 1 ≤ fee p
  volume : Fintype.card (Sheet ι V × (aMask p Y).Idx) * ((c : ℝ) * M p) ≤ exp (M p)
  covers : 100 * fee p ≤ cost p
  error : exp (-((rate L : ℝ) * M p) + 100 * fee p) ≤ noise p

/-! ## Verification -/

private lemma clock_ok (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, SmallClock (aMask p Y) (probe p) := by
  have h := light_aMask L Y
  filter_upwards [little_light_bound h zero_lt_one, h.card.bound_one,
    (h.card.mul (Sublight.const_pow h (max 1 (Fintype.card Y : ℝ)))).bound_one] with p ho hc hn
  rw [one_mul] at ho
  have hp : p.light ≤ probe p := Nat.le_ceil _
  exact ⟨Nat.cast_le.mp (ho.trans hp), hc.trans (Real.exp_le_exp.mpr hp),
    hn.trans (Real.exp_le_exp.mpr hp)⟩

private lemma light_le_M (L : ℕ) (C : ℝ) :
    ∀ᶠ p in fast L, C * p.light ≤ M p := by
  filter_upwards [M_eq L, ((light_little L).const_mul_left C).bound (pow_pos (lam_pos L) 20)]
    with p hm h
  rw [hm]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

private lemma probe_le_M (L C : ℕ) :
    ∀ᶠ p in fast L, C * probe p ≤ M p := by
  filter_upwards [light_le_M L (C * 2)] with p h
  rw [mul_assoc] at h
  have h' : (probe p : ℝ) ≤ 2 * p.light :=
    (Nat.ceil_lt_add_one p.light_pos.le).le.trans
      (by linarith only [p.light_ge_one])
  exact_mod_cast (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg C)).trans h

private lemma vol_ok (L : ℕ) (Y : Type) [Fintype Y] (x c : ℝ) :
    ∀ᶠ p in fast L, (x * Fintype.card (aMask p Y).Idx) * (c * M p) ≤ exp (M p) := by
  have h := ((Sublight.const x).mul (light_aMask L Y).card).mul
    ((Sublight.const c).mul (sublight_M L))
  filter_upwards [h.bound_one, light_le_M L 1] with p hp h'
  rw [one_mul] at h'
  exact hp.trans (Real.exp_le_exp.mpr h')

private lemma gap {a b : ℕ} (h : b < a) (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, c * (m L : ℝ)^k * lam L ^ a ≤ lam L ^ b := by
  have ht := (lam_small k).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L hL
  change c * (lam L * (m L : ℝ)^k) ≤ 1 at hL
  have hpos := (lam_pos L).le
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  calc
    _ = (c * (lam L * (m L : ℝ)^k)) * lam L ^ a := by rw [pow_succ]; ring
    _ ≤ lam L ^ a := mul_le_of_le_one_left (by positivity) hL
    _ ≤ _ := pow_le_pow_of_le_one hpos (lam_le_one _) (by omega)

private lemma pay (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * (m L : ℝ)^k * M p ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 20) c k] with L h
  filter_upwards [M_eq L] with p hm
  rw [hm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma pay' (c : ℝ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * M p ≤ fee p := by
  simpa only [pow_zero, mul_one] using pay c 0

private lemma order_ok (c : ℕ) :
    ∀ᶠ L in atTop, ∀ p : Pace L, ∀ i, c * M p / retain p i ≤ allowance p i := by
  filter_upwards [gap (by decide : 17 < 20) c 0] with L h p i
  rw [pow_zero, mul_one] at h
  have hr : lam L ^ 10 * p.w i ≤ retain p i := Nat.le_ceil _
  apply Nat.le_floor
  have := lam_pos L
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < retain p i by exact_mod_cast retain_pos p i)
  calc
    _ ≤ (c : ℝ) * M p := by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ c * lam L ^ 20 * p.N := by rw [mul_assoc]; gcongr; exact M_le p
    _ ≤ lam L ^ 17 * p.N := by gcongr
    _ = lam L ^ 7 * p.D i * (lam L ^ 10 * p.w i) := by rw [← p.wD i]; ring
    _ ≤ _ := by gcongr

private lemma slice (L : ℕ) (Y : Type) (c : ℕ) (i : Samples L) :
    ∀ᶠ p in fast L,
      (aMask p Y).total i * ((c : ℝ) * retain p i + 1) ≤
        2*(c*2+1) * (m L : ℝ)^100 * lam L ^ 10 * p.N := by
  have hm : (1:ℝ) ≤ m L := by exact_mod_cast m_pos L
  have := lam_pos L
  filter_upwards [((tendsto_natCast_atTop_atTop.comp (tendsto_w i)).const_mul_atTop
    (pow_pos this 10)).eventually_ge_atTop 1] with p hw
  change 1 ≤ lam L ^ 10 * p.w i at hw
  have hr : (retain p i : ℝ) ≤ 2 * (lam L ^ 10 * p.w i) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [two_mul]; gcongr)
  calc
    _ ≤ (2 * (m L : ℝ)^100 * p.D i) *
        (c * (2 * (lam L ^ 10 * p.w i)) + lam L ^ 10 * p.w i) := by
          gcongr
          simp only [aMask, Seed.slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, two_mul, add_mul]
          gcongr
          exact le_self_pow₀ hm (by decide)
    _ = _ := by rw [← p.wD i]; ring

private lemma exact_ok (Y : Type) (c : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∑ i, (aMask p Y).total i * ((c : ℝ) * retain p i + 1)) ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 10) (2*(c*2+1)) 101] with L h
  filter_upwards [eventually_all.mpr (slice L Y c)] with p hs
  apply le_trans (Finset.sum_le_sum (fun i _ => hs i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.N))
  exact le_of_eq (by ring)

private lemma jets_ok (Y : Type) [Fintype Y] {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, JetPlan p Y c q := by
  filter_upwards [pay' 1, pay' c, pay' (2+c+(q+2)*(1+c)), exact_ok Y c, order_ok c]
    with L hm hcm hlog hex ho
  filter_upwards [clock_ok L Y, vol_ok L Y 1 c, probe_le_M L 1, hm, hcm, hlog, hex]
    with p hclock hslots hd hm hcm hlog hex
  rw [one_mul] at hd hm hslots
  refine ⟨hclock, hslots, hc, hq, ?_, hex, ho p, hcm, hm, (probe_pos p).trans hd⟩
  calc
    _ ≤ M p + (M p : ℝ) + c * M p +
        (M p * (q+2) + (q+2) * (c * M p)) := by gcongr
    _ ≤ _ := le_trans (le_of_eq (by ring)) hlog

private lemma rank_ok {L : ℕ} (h : 0 < L) :
    2 ≤ rate L ∧ (2:ℝ) / rate L ≤ exp (-200 * R L) := by
  have hR := R_pos h
  have ha : 2 ≤ rate L := le_self_pow₀ (by decide) (by omega)
  refine ⟨ha, Real.log_le_iff_le_exp (by positivity) |>.mp ?_⟩
  rw [Real.log_div (by positivity) (by positivity), rate]
  push_cast
  rw [Real.log_pow]
  push_cast
  have hR' : (1:ℝ) ≤ R L := by exact_mod_cast hR
  nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma error_ok {L : ℕ} (h : 1 ≤ L) :
    ∀ᶠ p in fast L, exp (-((rate L : ℝ) * M p) + 100 * fee p) ≤ noise p := by
  have hR : L^2 ≤ R L := pow_le_pow_right₀ h (by decide)
  have hpos := R_pos h
  have hl := lam_pos L
  have hl1 := lam_le_one L
  have hi : 1 ≤ (lam L)⁻¹^3 := one_le_pow₀ ((one_le_inv₀ hl).mpr hl1)
  have ha : 2^7 * (lam L)⁻¹^23 ≤ rate L := by
    rw [lam, inv_inv, ← pow_mul, ← pow_add, rate]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha' : 2^7 * (lam L)⁻¹^3 ≤ rate L * lam L ^ 20 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (pow_nonneg hl.le 20))
    exact le_of_eq (by field_simp)
  filter_upwards [M_eq L] with p hm
  apply Real.exp_le_exp.mpr
  rw [hm, fee, ← mul_assoc, ← mul_assoc, ← neg_mul, ← add_mul, ← neg_mul _ (p.N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [ha', hi, show lam L ^ 8 ≤ 1 from pow_le_one₀ hl.le hl1]

private lemma cover_ok :
    ∀ᶠ L in atTop, ∀ p : Pace L, 100 * fee p ≤ cost p := by
  filter_upwards [gap (by decide : 7 < 8) 100 0] with L h p
  rw [pow_zero, mul_one] at h
  rw [fee, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma log_K :
    ∀ᶠ L in atTop, Real.log (K L (depth L)) ≤ (m L : ℝ)^2 := by
  filter_upwards [Kbits_upper, pow_le_m_nat 2 4, eventually_ge_atTop 1] with L hb h hL
  have hb' : Kbits L (depth L) ≤ m L ^ 2 :=
    (Nat.le_mul_of_pos_right _ (r_pos hL)).trans ((hb _ le_rfl).trans
      (by rw [mul_comm 4, mul_assoc, sq (m L)]; gcongr))
  rw [K_eq]
  push_cast
  rw [Real.log_pow]
  have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) this).trans (by exact_mod_cast hb')

theorem scheduled (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, 2 ≤ rate L ∧
      ∀ (V : ℕ) [NeZero V], V ≤ K L (depth L) →
        ∀ᶠ p in fast L, Schedule p ι Y V c q := by
  filter_upwards [jets_ok Y hc hq, pay (c+1) 2, log_K, cover_ok, eventually_ge_atTop 1]
    with L hj hp hl hcov hL
  obtain ⟨ha, hr⟩ := rank_ok hL
  refine ⟨ha, fun V _ hV => ?_⟩
  have hv : Real.log V ≤ (m L : ℝ)^2 :=
    (Real.log_le_log (by exact_mod_cast NeZero.pos V) (Nat.cast_le.mpr hV)).trans hl
  filter_upwards [hj, hp, probe_le_M L ((V * rate L)^c),
    vol_ok L Y (Fintype.card (Sheet ι V)) c, error_ok hL] with p hj hp ht hvol he
  refine ⟨hj, ha, hr, ht, ?_, by rwa [Fintype.card_prod, Nat.cast_mul], hcov p, he⟩
  apply le_trans _ hp
  rw [mul_right_comm _ ((m L : ℝ)^2), add_mul, add_mul, one_mul]
  exact add_le_add (by gcongr) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj.m_pos) (one_le_pow₀ (by exact_mod_cast m_pos L)))

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
