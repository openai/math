module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Rails
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Stability from supports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

variable {A B : ∀ [Tick], Alphabet}

section

variable {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}
variable {obj : ∀ [Tick] {B}, Port A B → X.Flag B → ℝ}
variable {z : ∀ [Tick], X.Flag A} {w : ∀ [Tick], X.Flag B}
variable {f : ∀ [Tick], Fee X} {den : ∀ [Tick], ℝ}
variable (s : Often (Surface.Plan.Support dial cap (2*cap / den) f obj z))
variable (p : ∀ [Tick], Port A B)

lemma double_range (hw : Fits w) : Often (w.InRange (-(2*cap)) (2*cap)) := by
  unfold Fits at hw
  pulse [hw] with h
  exact h.mono (by linarith [cap_ge]) (by linarith [cap_ge])

include s

lemma fare (hb : Often (w.InRange (-(2*cap)) (2*cap))) (cost : ∀ [Tick], ℝ)
    (hc : Often ((↑(2*cap / den : ℝ) : EReal) * f.pay w ≤ ↑cost)) :
    ink (obj p w) ≤ dot (X.run p z) w + ink cost := by
  rw [dot_pair]
  have e : 2 * ink (1000*dial*cap*cap) = 0 := by rw [err, mul_zero]
  conv_rhs => rw [← add_zero (ink _ + _), ← e, ← ink_two_mul, ← ink_add, ← ink_add]
  apply ink_le
  pulse [s, hb, hc] with s b c
  rw [show 2 * (1000*dial*cap*cap) = 1000*dial*cap*(2*cap) by ring,
    ← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add]
  exact (s.test p w _ (by linarith [cap_ge]) b).trans (by gcongr)

lemma ticket (hz : Tame z) (hd : Often (0 < den)) (hw : Free den f w) :
    ∃ v : ∀ [Tick], X.Flag B, Hazy w v ∧ ink (obj p v) ≤ dot (X.run p z) w := by
  obtain ⟨v,e,fv,ε,hε,h⟩ := hw
  have a : ink (obj p v) ≤ dot (X.run p z) v + ink (2*ε) := by
    apply fare s p (double_range fv)
    pulse [h,hd] with h d
    have c := cap_pos
    have hp : f.pay v ≤ ↑(ε * den / cap : ℝ) :=
      (le_add_of_nonneg_right
        (EReal.coe_nonneg.mpr (mul_nonneg c.le f.total_nonneg))).trans h
    refine (mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr (by positivity))).trans ?_
    rw [← EReal.coe_mul, show (2*cap / den) * (ε * den / cap) = 2*ε by field_simp]
  rw [ink_two_mul,hε,mul_zero,add_zero,dot_comm, ← e.gsubst_dot (hz.run p), dot_comm] at a
  exact ⟨v,e,a⟩

end

variable {L : ∀ [Tick], Mill} {r : ∀ [Tick], Recipe L A}

lemma Setup.mass (h : Setup r) : Often (0 < r.mass) := by
  pulse [h.law] with l
  exact l.mass_pos

namespace Success

variable {d : ∀ [Tick], (plan r).Draw}
variable (h : Success d)
include h

lemma rail : Often (Surface.Plan.Support dial cap (2*cap / r.mass)
    (L.F.cost r.side) (plan r).boardPair d.y) := by
  pulse [h.passed] with g
  exact support g

lemma self_plus :
    dot d.y d.y + ink (penalty d) ≤ ink (r.board (.refl A) d.y) := by
  rw [h.remove _ h.tame (Hazy.refl _)]
  exact h.own_le

lemma self_bound : dot d.y d.y ≤ ink (r.board (.refl A) d.y) :=
  (le_add_of_nonneg_right h.pn).trans h.self_plus

variable (p : ∀ [Tick], Port A B)

lemma test (w : ∀ [Tick], L.F.board.Flag B)
    (hw : Tame w) (fr : Free r.mass (L.F.cost r.side) w) :
    ink (r.board p w) ≤ dot (L.F.board.run p d.y) w := by
  obtain ⟨_, e, a⟩ := ticket h.rail p h.tame h.mass fr
  rwa [h.remove p hw e]

lemma price (w : ∀ [Tick], L.F.board.Flag B)
    (hw : Tame w) (hb : Often (w.InRange (-(2*cap)) (2*cap)))
    (cost : ∀ [Tick], ℝ)
    (hc : Often ((↑(2*cap / r.mass : ℝ) : EReal) * (L.F.cost r.side).pay w ≤ ↑cost)) :
    ink (r.board p w) ≤ dot (L.F.board.run p d.y) w + ink cost := by
  rw [h.remove p hw (Hazy.refl _)]
  exact fare h.rail p hb cost hc

lemma slack (w : ∀ [Tick], L.F.board.Flag B)
    (hw : Tame w) (hb : Often (w.InRange (-(2*cap)) (2*cap)))
    (δ : ∀ [Tick], ℝ)
    (hp : Often ((L.F.cost r.side).pay w ≤ (L.F.cost r.side).pay d.y + ↑δ)) :
    ink (r.board p w) - ink (r.board (.refl A) d.y) ≤
      dot (L.F.board.run p d.y) w - dot d.y d.y + ink (2*cap / r.mass * δ) := by
  have a := h.price p w hw hb (penalty d + 2*cap / r.mass * δ) (by
    pulse [hp, h.law, h.passed] with hp l g
    have pos : (0 : EReal) ≤ ↑(2*cap / r.mass : ℝ) :=
      EReal.coe_nonneg.mpr (div_nonneg (by linarith [cap_ge]) l.mass_pos.le)
    refine (mul_le_mul_of_nonneg_left hp pos).trans ?_
    rw [EReal.left_distrib_of_nonneg_of_ne_top pos (EReal.coe_lt_top _).ne,
      (own l g).2.1, ← EReal.coe_mul, ← EReal.coe_add])
  rw [ink_add] at a
  linarith [h.self_plus]

variable {d' : ∀ [Tick], (plan r).Draw}

lemma toward (k : Success d') : dot d'.y d'.y ≤ dot d.y d'.y := by
  have a := h.price (.refl A) _ k.tame (double_range k.fits) (penalty d') (by
    pulse [k.law, k.passed] with l g
    exact (own l g).2.1.le)
  simp only [Rack.run_refl] at a
  exact le_of_add_le_add_right (k.self_plus.trans a)

lemma stable (k : Success d') : Hazy d.y d'.y := by
  apply Hazy.of_pair
  linarith [h.toward k, k.toward h, dot_comm d.y d'.y]

lemma port (q : ∀ [Tick], Port A B) (e : ∀ i : ∀ [Tick], r.cell,
      Hazy ((r.slot i.1).run p (r.x i)) ((r.slot i.1).run q (r.x i))) :
    Hazy (L.F.board.run p d.y) (L.F.board.run q d.y) := by
  have fit : Fits (L.F.board.run q d.y) := by
    have g := h.fits
    unfold Fits at *
    pulse [g] with g
    exact L.F.board.run_inRange _ g
  have a := h.price p _ (h.tame.run q) (double_range fit) (penalty d) (by
    simp only [Fee.pay_run]
    pulse [h.law, h.passed] with l g
    exact (own l g).2.1.le)
  have f : ink (r.board p (L.F.board.run q d.y)) = ink (r.board (.refl A) d.y) := by
    unfold Recipe.board
    apply ink_avg_congr
    intro i
    simp only [Beam.flag_run, Rack.run_refl]
    have t := ((h.bench i.1).preserve h.works).tame h.tame
    exact ((e i).gsubst_dot (t.run q)).trans (dot_run q _ _)
  rw [f] at a
  apply Hazy.of_pair
  rw [dot_run,dot_run]
  linarith [h.self_plus]

end Success

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
