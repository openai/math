module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.SlideView
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-! # Relative seen-square for same-stamp sales -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Pair.Illum
open Gear
open _root_.CategoryTheory DG PIT Supply Emission Filter ULPlan

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (x : Years K T) (U : UFrame I) (F : Face) (m n : T.Records)

def StampAE : Prop :=
  ∀ᶠ i in U.f,
    ((x.stage U).bill F m).stamp.batch i =
    ((x.stage U).bill F n).stamp.batch i

/-- The yearly actual value (with stamp), on a generator and test. -/
abbrev yearSight (v : (x.scene U F m).seed.Obj)
    (p : ((x.stage U).bill F m).test.Packet) :=
  (x.viewer m).obj (((x.stage U).bill F m).plate v p.val).box

/-- A common test. -/
structure Eyelet where
  left : ((x.stage U).bill F m).test.Packet
  ok : ((x.stage U).bill F n).edict.program.ok left.val

variable {x U F m n}

abbrev Eyelet.right (p : x.Eyelet U F m n) : ((x.stage U).bill F n).test.Packet :=
  ⟨_,p.ok⟩

/-- Live on the same domains; lemma to avoid expensive defeq. -/
theorem Eyelet.live (p : x.Eyelet U F m n)
    (h : (x.stage U).Includes F m F n) (v) :
    ((x.stage U).bill F m).studio.roll.live v p.left ↔
      ((x.stage U).bill F n).studio.roll.live ((h.seeds F.plainHead.eff).obj v) p.right := by
  let P := F.plainHead.Live
    (0 + (v.1.val.sheet v.2).tag + p.left.val.tag)
  show P ↔ _
  exact (Iff.rfl : P ↔ P)

/-- A choice of identification that this next is literally transporting
the generators by inclusion. Available from Sale. -/
abbrev Ferry (h : (x.stage U).Includes F m F n) (c : Seal.Mode) :=
  ((x.scene U F m).gen c).post (x.next U c F m F n).h ≅
    ((x.scene U F n).gen c).pre (h.seeds F.plainHead.eff)

variable (x U F m n)

/-- Relative agreement for any common rank-one test.

Under **any** choice of generator iso exhibiting inclusion through
next, and any choice of positive identifications (Sightlines),
the `seen` functors agree (one composed with next)
even relative to those identifications at all generators where positive.

Reading `(jumpIso (rankedJump ae)).hom`: the total readout of the
identity between the eventually-equal values (fallback irrelevant).
In particular on authentic positive values one may interpret
this as the actual ultra-class of the identity, by separate
legitimacy of readouts. -/
def YStamp : Prop :=
  ∀ (h : (x.stage U).Includes F m F n) (c : Seal.Mode)
    (w : Ferry h c)
    (Y : Mint ((x.stage U).bill F m).reader.heart) (a : ℝ), Y.Good a →
    ∀ (s : ((x.stage U).bill F m).studio.Sightline F.cone c Y)
      (t : ((x.stage U).bill F n).studio.Sightline F.cone c Y)
      (p : x.Eyelet U F m n),
      ((x.stage U).bill F m).test.rank p.left = 1 →
      let j := h.seeds F.plainHead.eff
      let B := ((x.stage U).bill F m).studio
      let R := ((x.stage U).bill F n).studio.seen F.cone c Y p.right
      ∃ i : (x.next U c F m F n).h ⋙ R ≅ B.seen F.cone c Y p.left,
        ((ofMap (x.next U c F m F n)).seq (studio
          ((x.stage U).bill F n).studio F.cone c Y p.right)).Gel
            (studio B F.cone c Y p.left) i ∧
        ∀ v, ∃ ae : ∀ᶠ k in U.f,
            x.yearSight U F n (j.obj v) p.right k = x.yearSight U F m v p.left k,
          ∀ u u',
            i.hom.app (((x.scene U F m).gen c).obj v) ≫ (s.iso v p.left u).hom =
            R.map (w.hom.app v) ≫ (t.iso (j.obj v) p.right u').hom ≫
              Y.up.map (jumpIso (rankedJump ae)).hom

end Emission.Years

class YStampLaw : Prop where
  square [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {P : x.Buttons} {s : ℕ → ℕ}
    {F : Face} {d d' : Deck U} {m n : T.Records}
    (src : x.Age U P s d F m) (tgt : x.Age U P s d' F n)
    (sale : Theme.Records.Augment U F m F n 1)
    (stamp : x.StampAE U F m n) : x.YStamp U F m n

end OAI.NumberTheory.Langlands.LatticeModifications
