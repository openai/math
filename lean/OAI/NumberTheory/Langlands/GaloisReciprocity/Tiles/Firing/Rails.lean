module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Load
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# The sample's own support

Self-support bounds the board output and its fee. We then remove the
cheapened-input approximation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

section
variable [Tick] {L : Mill} {A B : Alphabet} {r : Recipe L A}

lemma expect_cell (r : Recipe L A) (f : r.cell → ℝ) :
    𝔼 i, f i =
      ∑ i, r.N⁻¹ * ((plan r).law i).expect fun a => f ((i,a.1),a.2) := by
  let e := Equiv.prodAssoc r.groups Bool r.modes
  let g := fun ia : r.groups × (Bool × r.modes) => f ((ia.1,ia.2.1),ia.2.2)
  refine (Fintype.expect_equiv e _ g fun _ => rfl).trans ?_
  change _ = ∑ i : r.groups,
    r.N⁻¹ * (FinLaw.unif (Bool × r.modes)).expect fun a => g (i,a)
  simp only [FinLaw.expect_unif, ← Finset.mul_sum, Nat.card_eq_fintype_card, Recipe.N]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul]
  ring

def term (r : Recipe L A) (p : Port A B) (z : L.F.board.Flag B) (i : r.cell) : ℝ :=
  pairing ((r.slot i.1).run p (shave (r.x i))) ((r.restrict i.1).flag z)

lemma board (h : Law r) (p : Port A B) (z : L.F.board.Flag B) :
    (plan r).boardPair p z = 𝔼 i, term r p z i := by
  rw [expect_cell, Surface.Plan.boardPair, c_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (plan r).m i / r.mass = r.N⁻¹ from by
    have := h.mpos; change r.m / (r.N * r.m) = _; field_simp]
  simp only [term, Score2.pairing_eq]
  rfl

def penalty (d : (plan r).Draw) : ℝ :=
  2*cap / r.mass * ((L.F.cost r.side).pay d.y).toReal

lemma support {d : (plan r).Draw} (g : pass r d) :
    Surface.Plan.Support dial cap (2*cap / r.mass) (L.F.cost r.side) (plan r).boardPair d.y := by
  obtain ⟨_, _, _, g⟩ := g
  have := g.support; rw [c_eq] at this; exact this

lemma own (h : Law r) {d : (plan r).Draw} (g : pass r d) :
    0 ≤ penalty d ∧
    (↑(2*cap / r.mass : ℝ) * (L.F.cost r.side).pay d.y : EReal) = ↑(penalty d) ∧
    d.y.pair d.y + penalty d ≤
      (plan r).boardPair (.refl A) d.y + 1000 * dial * cap * cap := by
  have pos : 0 < 2*cap / r.mass := div_pos (by linarith [cap_ge]) h.mass_pos
  have a := (support g).self
  have nn := (L.F.cost r.side).pay_nonneg (h.works.sound.cost_total _) d.y
  have top : (L.F.cost r.side).pay d.y ≠ ⊤ := by
    intro e
    rw [e, EReal.coe_mul_top_of_pos pos, ← EReal.coe_add] at a
    exact (not_le_of_gt (EReal.coe_lt_top _)) ((by simp : ⊤ ≤ (↑(d.y.pair d.y) : EReal) + ⊤).trans a)
  have eq : (↑(2*cap / r.mass : ℝ) * (L.F.cost r.side).pay d.y : EReal) = ↑(penalty d) := by
    rw [penalty, EReal.coe_mul, EReal.coe_toReal top
      (ne_of_gt ((show (⊥ : EReal) < 0 by simp).trans_le nn))]
  rw [eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at a
  exact ⟨mul_nonneg pos.le (EReal.toReal_nonneg nn),eq,a⟩
end

lemma err : ink (1000 * dial * cap * cap) = 0 := by
  have : ink (1000 * dial * cap * cap) = ink (1000 * (cap⁻¹ * cap⁻¹)) := by
    apply ink_congr
    pulse
    unfold dial
    have := cap_pos
    field_simp
  rw [this, ink_std_mul, ink_mul cap_err.moderate cap_err.moderate,
    ink_eq_zero.mpr cap_err, mul_zero, mul_zero]

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}

lemma Setup.rails (h : Setup r) {B : ∀ [Tick], Alphabet}
    (p : ∀ [Tick], Port A B) (z : ∀ [Tick], L.F.board.Flag B) :
    ink ((plan r).boardPair p z) = ink (𝔼 i, term r p z i) := by
  apply ink_congr
  pulse [h.law] with h
  exact board h p z

namespace Success

open Analysis.Langlands

variable {d : ∀ [Tick], (plan r).Draw}
variable (h : Success d)
include h

lemma pn : 0 ≤ ink (penalty d) := by
  apply ink_nonneg
  pulse [h.law, h.passed] with l g
  exact (own l g).1

lemma own_le :
    dot d.y d.y + ink (penalty d) ≤ ink ((plan r).boardPair (.refl A) d.y) := by
  rw [dot_pair]
  conv_rhs => rw [← add_zero (ink _), ← err]
  rw [← ink_add, ← ink_add]
  apply ink_le
  pulse [h.law, h.passed] with l g
  exact (own l g).2.2

lemma bounds : Tame d.y ∧ Moderate base (glim (penalty d)) := by
  let p : ∀ [Tick], Port A A := .refl A
  obtain ⟨i, hi⟩ := select_high (term r p d.y)
  let x : ∀ [Tick], (r.slot i.1).Flag A := (r.slot i.1).run p (shave (r.x i))
  let y : ∀ [Tick], (r.slot i.1).Flag A := (r.restrict i.1).flag d.y
  have hx : Tame x := ((h.close i).symm.tame (h.cheap i).tame).run p
  have yy : dot y y = dot d.y d.y := ((h.bench i.1).preserve h.works).self d.y
  have pair : dot d.y d.y + ink (penalty d) ≤ dot x y := by
    refine h.own_le.trans ?_
    rw [h.rails]
    exact ink_le hi
  have := gap2_nonneg x y
  rw [gap2_eq, yy] at this
  exact ⟨tame_dot.mpr ((tame_dot.mp hx).of_le (power_nn _) (by linarith [h.pn])),
    moderate_ink.mp ((tame_dot.mp hx).of_le h.pn (by linarith [power_nn d.y, h.pn]))⟩

lemma tame : Tame d.y := h.bounds.1


lemma fee : Costs base (r.mass / cap) ((L.F.cost r.side).pay d.y) := by
  refine ⟨penalty d, h.bounds.2, ?_⟩
  pulse [h.law, h.passed] with l g
  obtain ⟨nn, pe, _⟩ := own l g
  have m := l.mass_pos
  have c := cap_pos
  calc
    _ = ↑(r.mass / cap / 2 : ℝ) * (↑(penalty d) : EReal) := by
      rw [← pe, ← mul_assoc, ← EReal.coe_mul,
        show r.mass / cap / 2 * (2 * cap / r.mass) = 1 by field_simp,
        EReal.coe_one, one_mul]
    _ ≤ _ := by
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm]
      exact mul_le_mul_of_nonneg_left (half_le_self (by positivity)) nn

lemma fits : Fits d.y := by
  unfold Fits
  pulse [h.passed] with g
  obtain ⟨_, _, _, g⟩ := g
  exact g.range

end Success

lemma Setup.remove (h : Setup r) {B : ∀ [Tick], Alphabet}
    (p : ∀ [Tick], Port A B) {z z' : ∀ [Tick], L.F.board.Flag B}
    (hz : Tame z) (e : Hazy z z') :
    ink (r.board p z) = ink ((plan r).boardPair p z') := by
  rw [h.rails]
  unfold Recipe.board
  apply ink_avg_congr
  intro i
  have s := (h.bench i.1).preserve (A := B) h.works
  exact ((h.close i).run p).gsubst_dot₂ (s.hazy e) ((h.cheap i).tame.run p) (s.tame hz)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
