module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Recovery
import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Price

/-!
# Recovery price accounting

Following paper 6 §i18, we check the budgets. For the regular term
only the bare wire and slow/head-inventory costs are allowed, plus a
small overhead. For the rank-loss term we may also spend the gathers of
scalar resources; we still need a saving. Two points requiring close
estimates are the moment-code loss and the change between slow-clock
masks; we need both losses in *total* (over all tracks and samples)
to be small even in bits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Filter Pace Seed Tiles Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_prod bits_congr bits_nonneg bits_subsingleton)

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y : Type} [Fintype Y]

section
variable {U V : Type} [Fintype U] [Fintype V]

private theorem log2_lb : (1/2 : ℝ) ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log2_ub : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem bits_le {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card U : ℝ) ≤ Real.exp (Real.log 2 * b)) :
    bits U ≤ b := by
  rcases isEmpty_or_nonempty U with _|_
  · rwa [bits_subsingleton]
  rw [bits_eq, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), mul_comm]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

private theorem card_bits [Nonempty U] :
    Real.exp (Real.log 2 * bits U) = (Fintype.card U : ℝ) := by
  rw [bits_eq, Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log]
  positivity

private theorem bits_increase [Nonempty V] {d : ℝ} (hd : 0 ≤ d)
    (h : (Fintype.card U : ℝ) ≤ Fintype.card V * Real.exp d) :
    bits U ≤ bits V + 2 * d := by
  apply bits_le (add_nonneg (bits_nonneg V) (by positivity))
  rw [mul_add, Real.exp_add, card_bits]
  refine h.trans ?_
  gcongr
  linarith only [mul_le_mul_of_nonneg_right log2_lb hd]

private theorem bits_mono [Nonempty V] (h : Fintype.card U ≤ Fintype.card V) :
    bits U ≤ bits V := by
  apply bits_le (bits_nonneg _)
  simpa [card_bits] using h

private theorem bits_pow {n : ℕ} (h : Fintype.card U ≤ 2 ^ n) :
    bits U ≤ n := by
  apply bits_le (by positivity)
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

end

private theorem choose_scale {n k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : (n : ℝ) ≤ k * Real.exp δ) (d : ℕ) :
    ((n+d).choose d : ℝ) ≤ (k+d).choose d * Real.exp (d * δ) := by
  have hs (i : ℕ) :
      ((n+1).ascFactorial i : ℝ) ≤ (k+1).ascFactorial i * Real.exp (i * δ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ,
        add_mul _ _ δ, one_mul, Real.exp_add]
      refine (mul_le_mul (b := (k + 1 + i : ℝ) * Real.exp δ) ?_ ih
        (by positivity) (by positivity)).trans ?_
      · linarith only [hn, mul_le_mul_of_nonneg_left (Real.one_le_exp hδ)
          (by positivity : 0 ≤ (i : ℝ) + 1)]
      · exact le_of_eq (by ring)
  specialize hs d
  simp only [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

theorem eventually_env (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ p : Pace L, bits (Env p Y) ≤ bits (SlowMono p Y) + 1 := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop (6 * Fintype.card Y))]
    with L hL p
  let a : ℝ := m L
  have ha : 1 ≤ a := by unfold a; exact_mod_cast m_pos L
  have ha' : 0 < a := by positivity
  let δ := 3 / a ^ 99
  have hd : 0 ≤ δ := by unfold δ; positivity
  rw [Env, SlowMono, Tensor.bits_pi, Tensor.bits_pi]
  have hs (i : Samples L) : bits (Simplex Y ((cMask p Y).total i)) ≤
      bits (Simplex Y (slowLen p i)) + 2 * (Fintype.card Y * δ) := by
    apply bits_increase (by positivity)
    rw [Simplex.card, Simplex.card]
    apply choose_scale hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (by positivity))
    simp only [cMask, slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    change a^100 * _ + 3 * a * _ ≤ a^100 * _ * (3 / a^99 + 1)
    exact le_of_eq (by field_simp; ring)
  refine (Finset.sum_le_sum (fun i _ ↦ hs i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  have hn : 6 * (Fintype.card Y : ℝ) ≤ a := by unfold a; exact_mod_cast hL
  unfold δ
  field_simp
  change a * _ * _ * _ ≤ _
  refine le_trans ?_ (pow_le_pow_right₀ ha (by decide : 2 ≤ 99))
  linarith only [mul_le_mul_of_nonneg_left hn ha'.le]

theorem spare_mul (L : ℕ) : (spare L : ℝ) * lam L ^ 30 = 1 := by
  simp only [spare, lam, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (by positivity)

/-- Cost of going from the moment-code dimension to raw tracks. -/
theorem track_bits (h : t.Good L) :
    bits (t.Tracks L) ≤ bits (t.Code L) + 4 := by
  have hl := lam_pos L
  have hs : bits t.P ≤ bits t.Start + 2 * lam L ^ 50 := by
    refine bits_increase (by positivity) (h.full.trans ?_)
    rw [add_comm]
    gcongr
    exact Real.add_one_le_exp _
  rw [Code, wire, ← bits_congr (Fintype.equivFin _), Tracks, Origins,
    Tensor.bits_pi, Tensor.bits_pi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Track, bits_prod]
  have h30 := pow_le_pow_of_le_one hl.le (lam_le_one L) (by decide : 30 ≤ 50)
  have he : (copies L : ℝ) * lam L^50 ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h30 (by positivity)).trans ?_
    rw [copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    linarith only [pow_le_one₀ (n := 30) hl.le (lam_le_one L)]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (copies L)), he]

theorem bits_split (t : Tiles) (L : ℕ) :
    bits (t.Tracks L) = bits t.Track + bits (t.Rest L) := by
  rw [bits_congr (t.expose (L := L) ⟨0, Nat.succ_pos _⟩), bits_prod]

theorem eventually_bend :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L →
      bend L * bits t.D ≤ 1 ∧ bend L * bits t.Track ≤ 1 + R L := by
  filter_upwards [(bend_small 40).eventually (ge_mem_nhds zero_lt_one)] with L hL t h
  have hc := mul_le_mul_of_nonneg_left (bits_pow h.coarse) (bend_nonneg L)
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (m L : ℝ), ← mul_assoc] at hc
  refine ⟨hc.trans hL, ?_⟩
  rw [Track, bits_prod, mul_add, ← bend_mul_H]
  exact add_le_add (hc.trans hL)
    (mul_le_mul_of_nonneg_left (bits_pow h.payload) (bend_nonneg L))

theorem eventually_broadcast :
    ∀ᶠ L in atTop, 1000 + 41 * bits (Rep L) ≤ (L : ℝ) ^ 10 ∧
      (L : ℝ) ^ 10 ≤ R L := by
  filter_upwards [eventually_ge_atTop 10] with L hL
  have h : bits (Rep L) ≤ ((L^2 * 30 + 1 : ℕ) : ℝ) := by
    apply bits_pow
    rw [Fintype.card_fin, copies, spare, ← pow_mul, pow_succ _ (_*30)]
    rw [mul_two]; gcongr; exact Nat.one_le_pow _ _ (by decide)
  push_cast at h
  have hl : (10 : ℝ) ≤ L := by exact_mod_cast hL
  rw [R, Nat.cast_pow]
  refine ⟨?_, pow_le_pow_right₀ (by linarith) (by decide)⟩
  have he : (L : ℝ)^2 * 10^8 ≤ (L : ℝ)^2 * L^8 := by gcongr
  linarith only [h, he, one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ L by linarith)]

private theorem bits_receipt {U V : Type} [Fintype U] [Fintype V] [Nonempty V] {w : ℝ}
    (hw : 0 ≤ w) (hv : Real.exp w ≤ Fintype.card V)
    (hu : (Fintype.card U : ℝ) ≤ Real.exp (-w) * Fintype.card V) :
    bits U ≤ bits V - w := by
  rw [← card_bits, Real.exp_le_exp] at hv
  apply bits_le (sub_nonneg.mpr <| hv.trans
    (mul_le_of_le_one_left (bits_nonneg _) log2_ub))
  rw [mul_sub, sub_eq_add_neg, add_comm, Real.exp_add, card_bits]
  refine hu.trans ?_
  gcongr
  exact mul_le_of_le_one_left hw log2_ub

theorem rank_bits [NeZero (M p)] {D : Type} [Fintype D]
    (hM : Real.exp (100 * R L) ≤ M p)
    (hD : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    bits D ≤ bits (K₀ p Y) + (bits (t.Head p) + bits t.Track) - 100 * R L := by
  rw [neg_mul] at hD
  have hv : M p ≤ Fintype.card (t.GateIdx p Y) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  rw [← bits_prod, ← bits_prod]
  exact bits_receipt (by positivity) (hM.trans (by exact_mod_cast hv)) hD

private theorem K_bits' {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [Nonempty U]
    (h : Fintype.card U ≤ Fintype.card (V × W)) :
    bits U ≤ bits V + bits W := by
  obtain ⟨v,w⟩ := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le h) |>.some
  have : Nonempty V := ⟨v⟩
  have : Nonempty W := ⟨w⟩
  rw [← bits_prod]
  exact bits_mono h

theorem passive
    (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
    {cost size : ℝ}
    (hs : 2 * cost ≤ size)
    (h : (19 + 1.11 * bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC +
      41 * bits (Rep L) ≤ cost) :
    Passive L (tmul (meshTensor WA WB AB BC) (broadcast (Rep L))) size cost := by
  apply ((passive_mesh ..).prod (passive_mesh L Unit (Rep L) (Rep L) (Rep L))).mono
  · rw [bits_subsingleton Unit]
    linarith only [h, hs, bits_nonneg WA, bits_nonneg WB, bits_nonneg BC, bits_nonneg (Rep L),
      mul_nonneg (bend_nonneg L) (bits_nonneg WA)]
  · rw [bits_subsingleton Unit]
    linarith only [h]

def pot (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  40 * bits (t.Code L) + 21 * (bits (t.Head p) + bits (SlowMono p Y))

def packet (p : Pace L) := bits (S₀ p) + 20 * bits (S₁ p)

theorem pot_eq (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [NeZero (M p)] :
    ((t.bundle p).shape p Y).gather = pot t p Y := by
  change 20 * bits (t.Code L) + bits (SlowMono p Y × t.Head p) +
    20 * bits (SlowMono p Y × t.Head p × t.Code L) = _
  simp only [bits_prod, pot]
  ring

theorem packet_eq (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = packet p := by
  change 20 * bits Unit + bits (S₀ p) + 20 * bits (S₁ p) = _
  rw [bits_subsingleton Unit, mul_zero, zero_add, packet]

private theorem small_bits {U : Pace L → Type} [∀ p, Fintype (U p)]
    (h : Sublight (fun p ↦ (Fintype.card (U p) : ℝ))) :
    ∀ᶠ p in fast L, bits (U p) ≤ p.light / 1000 := by
  filter_upwards [h.bound (show (0 : ℝ) < 1/2000 by norm_num)] with p hp
  have := p.light_pos
  apply bits_le (by positivity)
  refine hp.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right log2_lb this.le]

theorem eventually_small_costs (t : Tiles) (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      2 * regularCost p Y (t.bundle p) ≤ p.light ∧
      ∀ s, 2 * thinCost p s Y (t.bundle p) ≤ p.light := by
  filter_upwards [small_bits (t.sublight_head L), small_bits (slowMono_sublight Y L),
    small_bits (scalar_A_sublight L 0), small_bits (scalar_C_sublight L 0),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * bits (t.Code L))),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * (L : ℝ)^10))]
    with p hd hs ha hc hw hl _
  change bits (S₀ p) ≤ _ at ha
  change bits (S₁ p) ≤ _ at hc
  simp only [regularCost, thinCost, pot_eq, packet_eq, packet, pot, forall_const]
  constructor <;> linarith [p.light_pos, Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_allowance (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L → ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      ∀ s, Allowance t p Y s := by
  filter_upwards [eventually_env Y, eventually_bend, eventually_broadcast]
    with L hE hB hc t ht
  obtain ⟨hc, hr⟩ := hc
  obtain ⟨hd, hp⟩ := hB t ht
  filter_upwards [eventually_small_costs t L Y,
    (tendsto_natCast_atTop_atTop.comp (tendsto_M L)).eventually
      (eventually_ge_atTop (Real.exp (100 * R L)))]
    with p hs hM _ s
  have hw := track_bits ht
  have hx := bits_split t L
  constructor
  · apply passive _ _ _ _ hs.1
    simp only [regWB, regAB, regBC, Deck, regularCost, pot_eq, pot, bits_prod]
    linarith only [hc, hE p, hd, hw, hx, (show bits t.Track = _ from bits_prod t.D t.P)]
  · intro D _ hD
    apply passive _ _ _ _ (hs.2 s)
    rw [thinCost, pot_eq, pot, packet_eq, packet, bits_prod (K₁ p Y), bits_prod (t.Head p)]
    linarith only [hc, hr, hE p, hp, hw, hx, rank_bits hM hD,
      K_bits' (card_K₀ p Y), K_bits' (card_K₁ p Y), Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_small (t : Tiles) (L : ℕ) :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)], (t.bundle p).Small p := by
  filter_upwards [((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Code L)))).bound
    (show (0 : ℝ) < 1/100 by norm_num)] with p hp _
  rwa [Bundle.Small, div_eq_inv_mul, ← one_div]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
