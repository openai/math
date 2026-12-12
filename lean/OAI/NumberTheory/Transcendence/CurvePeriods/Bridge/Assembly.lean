module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Allowance
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tune

/-!
# From exchange to bridge

The analogue of paper 6 Bridge (§i12, i17–18). Our variant is directly
in a protocol/price language and uses the exchange and Weyl filtration
adapted to our choice of seeds. Here we combine:

* Amplification and the high path formula;
* Low-side recovery and its price analysis;
* Arithmetic tuning and precision tracking.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L}

open Real (exp)

/-- Log gain from amplification of fault suppression. -/
def saving (p : Pace L) : ℝ := copies L * (M p : ℝ)

def request (p : Pace L) : ℝ := (m L : ℝ) ^ 20 * p.N

structure Enough (p : Pace L) : Prop where
  height : tally p ≤ lam L ^ 4 * p.N
  error :
    exp (tally p - digits p) + exp (22*p.light - saving p) ≤ exp (-request p)

private theorem exp_sum_le {a b c : ℝ} (ha : a ≤ c-1) (hb : b ≤ c-1) :
    exp a + exp b ≤ exp c := by
  refine (add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb)).trans ?_
  rw [← mul_two]
  calc
    _ ≤ exp (c-1) * exp 1 := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

theorem eventually_enough :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Enough p := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop 2),
    tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    (lam_small 30).eventually (ge_mem_nhds zero_lt_one)]
    with L hm hl h30
  have hl0 := lam_pos L
  have hd : 0 < lam L ^ 4 - lam L ^ 6 := by
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hl0 hl (by decide))
  filter_upwards [M_eq L, ((light_little L).const_mul_left 100).bound hd] with p hM hp
  have hn : (1 : ℝ) ≤ p.N := by exact_mod_cast p.N_pos
  have ht : tally p ≤ lam L ^ 4 * p.N := by
    rw [tally, gateBudget, add_comm, ← le_sub_iff_add_le, ← sub_mul]
    simpa [Real.norm_eq_abs, abs_of_pos, p.light_pos] using hp
  have hx : tally p ≤ p.N :=
    ht.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hl0.le hl.le))
  have hs : digits p ≤ saving p := by
    rw [digits, saving, hM, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_mul_le_mul_right _ (pow_pos hl0 10)
    rw [mul_assoc, ← pow_add, copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    rw [mul_comm]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0.le hl.le (by decide)) (by positivity)).trans h30
  have hr : p.N ≤ request p :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast m_pos L))
  have he : 2 ^ 10 * request p ≤ digits p := by
    rw [digits, request, show 30 = 10+20 by rfl, pow_add, mul_assoc]
    gcongr
    exact_mod_cast hm
  refine ⟨ht, exp_sum_le ?_ ?_⟩ <;> linarith only [hx, hs, he, hr, hn, p.light_le]

variable {n Y τ : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
  {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ} {views : (qbar →+* ℂ) → τ → Prop}
  {s : ℕ} {t : Tiles} {e : n ↪ Lane L}

local notation "inc" => algebraMap qbar ℂ

namespace Exchange

variable (E : Exchange t p Y e s hi) (h : Room p s)

theorem amplified {ξ : ℂ} {S}
    (hs : Runs inc S (E.blueprint h ξ)) (b : Call t p Y s)
    (hw : ‖h.swing e hi b.1 b.2.1‖ ≤ exp (2*p.light)) :
    ‖(E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b)‖ ≤
      exp (22*p.light - saving p) := by
  rw [E.perfect_all, norm_neg]
  rw [show 22*p.light - saving p =
    knob p + (2*p.light + -saving p) + knob p by unfold knob; ring,
    response, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine op_mul (op_mul hs.drain.precise.right ?_) hs.feed.precise.right
  rw [Real.exp_add]
  refine (Matrix.opNorm_kronecker_le ..).trans (mul_le_mul hw
    ((Matrix.opNorm_map_le _ _ (fun x ↦ (norm_C x).le)).trans ?_)
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [saving, ← mul_neg, Real.exp_nat_mul]
  exact t.norm_remnant E.fault (E.norm_order b) (Fin.last _)

variable [NeZero (M p)]

theorem bridgeStep (low : E.Low views lo) (henough : Enough p)
    (hfee : FeeOK p Y e s)
    (allow : Allowance t p Y s)
    (swing : ∀ o (d : SlowOps p Y), ‖h.swing e hi o d‖ ≤ exp (2*p.light))
    (tune : ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∃ S, Runs inc S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E) :
    BridgeStep p s Y (t.bundle p) e views hi lo := by
  refine ⟨E.path h, E.path_zero h, fun ξ hξ ↦ ?_⟩
  obtain ⟨d, hb⟩ := E.height
  obtain ⟨S, hs, hl⟩ := tune ξ hξ
  have high := hs.playAll hfee hb (show ‖_ - E.perfect‖ ≤ _ from E.high)
  have ht : gateBudget p ≤ tally p :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) p.light_pos.le)
  have hd := hb.den.mono (ht.trans henough.height)
  refine ⟨d, exportTensor (S.playAll e E.gate), hd.ne, hd.integral, hd.house, ?_, ?_, ?_, ?_⟩
  · intro i a
    rw [← coeff_C_mul, exportTensor]
    exact mem_ints.mp ((high _).budget.clears _ _) a
  · intro σ i
    rw [exportTensor, ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _)]
    exact (Matrix.entry_le_opNorm ..).trans (((high _).budget.mono henough.height).house σ)
  · intro i
    have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
    rw [E.path_order h hne, exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans
        ((add_le_add (high _).precise.error (E.amplified h hs _ (swing ..))).trans henough.error))
  · intro σ v hv
    obtain ⟨B, he, hm⟩ := (hl σ).low h allow (low σ v hv)
    refine ⟨_, hm, fun i ↦ ?_⟩
    rw [exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      (((hs.place σ).playAll hfee hb he _).precise.error.trans
        ((le_add_of_nonneg_right (Real.exp_pos _).le).trans henough.error))

end Exchange

theorem SwapToBridge.assemblyStep : SwapToBridge := by
  intro n τ Y _ _ _ views hi lo hswap
  filter_upwards [hswap, eventually_room, eventually_enough, eventually_allowance Y]
    with L hL hr he ha
  simp only [← Finset.mem_range]
  rw [eventually_all_finset]
  intro s hs
  rw [Finset.mem_range] at hs
  obtain ⟨t, ht, hx⟩ := hL s hs
  filter_upwards [hr, he, ha t ht, hx,
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_tune Y t e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_swing Y e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_fee Y e s),
    eventually_small t L, (tendsto_M L).eventually (eventually_gt_atTop 0)]
    with p room enough allow ex tune swing fee small hM
  have : NeZero (M p) := ⟨hM.ne'⟩
  refine ⟨t.bundle p, small, fun e ↦ ?_⟩
  obtain ⟨E, hE⟩ := ex e
  exact E.bridgeStep (room s hs) hE enough (fee e) (allow s)
    (swing e (room s hs)) (tune e (room s hs) E)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
