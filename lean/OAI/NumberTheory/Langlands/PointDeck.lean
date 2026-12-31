module

public import OAI.NumberTheory.Langlands.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Restricted
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Deck: stage on restricted wires over a regular sub-system

Basic setup for point separation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

abbrev deck := W.stage U false
abbrev board (X : W.N) := (W.deck U).F.bundle X
abbrev space := Point (W.deck U).H

abbrev Has {X : W.N} (p : (W.ofN X).Cut) := U.mem (X := W.toN X) p
abbrev showCut {X} (u : (W.board U X).Cut) : (W.ofN X).Cut :=
  (W.deck U).realize.cut u
abbrev own {X : W.N} (p : (W.ofN X).Cut) := (W.deck U).descend p
abbrev shade (x : W.space U) {X : W.N} (p q : (W.ofN X).Cut) :=
  x.spGap (W.board U X) (W.own U p) (W.own U q)
abbrev down (x : Point R) : W.space U := x.restrict (W.deck U).realize.toMap

structure Body : Prop where
  good : (W.horiz U false).Good false

theorem body [ResolutionAPI false] [RegularResolutionAPI] (r : U.Regular) : W.Body U :=
  ⟨W.horiz_good r false (by simp)⟩


theorem _root_.OAI.NumberTheory.Langlands.WireSys.Sub.deck_mem {X} {p : R.wires.pred X} (hp : (R.ofN X).Clear p) :
    U.mem p := by
  obtain ⟨i, rfl⟩ := (R.exists_sub_nGen_iff X p).mpr hp
  convert U.map i.incl U.top using 1
  exact (Mor.push_top _).symm

theorem clear_has {X : W.N} {p : (W.ofN X).Cut} (h : (W.ofN X).Clear p) :
    W.Has U p := U.deck_mem h

variable {X : W.N}

theorem display_rk (u : (W.board U X).Cut) : rk (W.showCut U u) = rk u :=
  (W.deck U).realize.emb.rk_app u

theorem display_gap (u v : (W.board U X).Cut) :
    gap (W.showCut U u) (W.showCut U v) = gap u v :=
  (W.deck U).realize.emb.gap_app u v

theorem display : Isometry (W.showCut U (X := X)) :=
  Isometry.of_dist_eq (W.deck U).realize.emb.dist_app

namespace Body

variable {W U} (h : W.Body U) {p q : (W.ofN X).Cut}
include h

theorem valid : (W.deck U).Valid false := W.stage_of_good h.good

theorem has (u : (W.board U X).Cut) : W.Has U (W.showCut U u) :=
  W.mem_realize h.good.toValid u

theorem show_own (hp : W.Has U p) : W.showCut U (W.own U p) = p :=
  ((W.hasCut_iff h.good.toValid).mpr hp).descend

theorem own_show (u : (W.board U X).Cut) : W.own U (W.showCut U u) = u :=
  (W.display U).injective (h.show_own (h.has u))


theorem degree (u : (W.board U X).Cut) :
    (W.ofN X).d (W.showCut U u) = (W.board U X).d u :=
  (W.deck U).realize.d_cut h.valid.cutExact u

theorem clear_iff (u : (W.board U X).Cut) :
    (W.ofN X).Clear (W.showCut U u) ↔ (W.board U X).Clear u := by
  unfold Bundle.Clear
  rw [h.degree]

theorem rational_iff (u : (W.board U X).Cut) :
    (W.ofN X).Rational (W.showCut U u) ↔ (W.board U X).Rational u := by
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot, h.degree]

theorem rational (hp : W.Has U p) (rp : (W.ofN X).Rational p) :
    (W.board U X).Rational (W.own U p) :=
  (h.rational_iff _).mp (by rwa [h.show_own hp])

theorem see (u : (W.board U X).Cut) : (W.board U X).Visible u := by
  have : (W.deck U).H.IsDense := h.good.dense
  exact (W.board U X).visible_of_dense u

theorem visible (hp : W.Has U p) : (W.ofN X).Visible p := by
  let m := (W.deck U).realize
  rw [← h.show_own hp]
  exact m.visible_cut m.ranked (h.see _)

theorem shade_show (x : W.space U) (u v : (W.board U X).Cut) :
    W.shade U x (W.showCut U u) (W.showCut U v) = x.spGap (W.board U X) u v := by
  unfold shade
  rw [h.own_show, h.own_show]


theorem shade_down (x : Point R) (hp : W.Has U p) (hq : W.Has U q) :
    W.shade U (W.down U x) p q = x.spGap (W.ofN X) p q := by
  let m := (W.deck U).realize
  exact (m.spGap_cut m.ranked x (h.see _) (h.see _)).trans
    (congrArg₂ (fun p q => x.spGap (W.ofN X) p q) (h.show_own hp) (h.show_own hq))

theorem shade_le (x : W.space U) (hp : W.Has U p) (hq : W.Has U q) :
    W.shade U x p q ≤ gap p q := by
  refine (x.spGap_le ..).trans_eq ?_
  rw [← W.display_gap, h.show_own hp, h.show_own hq]

variable [IntervalAPI]

theorem gauge (Y : (W.deck U).H.C) : ∃ X, Nonempty (ArrowGauge Y (W.board U X)) :=
  h.valid.generates.gauge _

theorem shade_ext {x y : W.space U}
    (e : ∀ ⦃X : W.N⦄ ⦃p q : (W.ofN X).Cut⦄, W.Has U p → W.Has U q →
      W.shade U x p q = W.shade U y p q) :
    x = y := by
  refine Point.ext fun Y => ?_
  obtain ⟨X, g⟩ := h.gauge Y
  obtain ⟨g⟩ := g
  rw [g.point x, g.point y, ← h.shade_show, ← h.shade_show, e (h.has _) (h.has _)]

end Body
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
