module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fee

/-!
# Paid frame on a live seed/test combination

Reads through the marked-array **vault** and the same receipts and order
cut used on the bare side of a record.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Bow

/-- Notation for a paid horizontal chamber. -/
structure Session (I : Type) where
  f : Starlight
  U : UFrame I
  F : Face
  m : f.records I
  c : Seal.Mode
  t : XP.Narrow (f.years I)
  a : ℚ

namespace Session

variable {I : Type} (S : Session I)
variable [Serre.Available.{0}]

abbrev B := S.f.bare S.U S.F S.m S.c
abbrev O := S.f.paid S.U S.F S.m S.c S.t S.a

abbrev seed (x : S.O.Seed) : S.B.Seed := (x.1, (0 : S.B.D))

abbrev test (p : S.O.Token) : S.B.Token :=
  Exchange.Borealis.reissue S.B p 0

abbrev port (x : S.O.Seed) (p : S.O.Token) :=
  Oriel.port S.U S.F S.m (S.seed x) (S.test p)

/-- Total fee. The width is the total width on the corresponding bare pair. -/
abbrev cost (x : S.O.Seed) (p : S.O.Token) : XP.Fee :=
  ⟨(S.port x p).tag.width, (S.O.fol.bill.plate x p.val).tag.yaw⟩

abbrev Live (x : S.O.Seed) (p : S.O.Token) : Prop :=
  (S.cost x p).Live S.F S.a

lemma cost_width (x : S.O.Seed) (p : S.O.Token) :
    (S.cost x p).width = x.1.val.width + S.O.w p :=
  congrArg (· + S.O.w p) (zero_add _)

lemma cost_yaw (x : S.O.Seed) (p : S.O.Token) :
    (S.cost x p).yaw = (show ℚ from x.2) + (show ℚ from S.O.fee p) :=
  congrArg (· + (show ℚ from S.O.fee p)) (zero_add _)

variable [Db.Law]

abbrev Finder := MoonFinder S.f S.U S.F S.m S.c S.t S.a

lemma ok (b : S.Finder) {x : S.O.Seed} {p : S.O.Token} (h : S.Live x p) :
    Oriel.Ok S.U S.m (S.port x p).box := by
  have ok := b.glass.v.ok (b.glass.valuable x p h)
  exact ok

abbrev pin (b : S.Finder) {x : S.O.Seed} {p : S.O.Token} (h : S.Live x p) :
    Mor (b.focus.Γ p (S.O.gen.obj x))
      (Oriel.vault S.U S.m (S.ok b h)) :=
  b.focus.frame x p h

/-- The paid frame reads the wage of total order directly. -/
lemma wage (b : S.Finder) {x : S.O.Seed} {p : S.O.Token} (h : S.Live x p)
    {r : Receipts ((S.f.years I).machine S.m) (S.port x p).box} (v : r.Valid S.U) :
    (S.pin b h).range =
      Oriel.cut S.t S.U S.F S.a S.m (S.cost x p).yaw (S.ok b h) r :=
  ((b.ready.snap x p h).hom_epic.range_seq _).trans
    (b.glass.v.claim (b.glass.valuable x p h) r v)

end Session
end Bow
end OAI.NumberTheory.Langlands.LatticeModifications
