module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Tied
public import OAI.NumberTheory.Langlands.LatticeModifications.SplicePile

/-!
# Splice witness around a charged spine
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]

abbrev base := P.t.bill U F P.a m
abbrev bill := P.torch.bill P.V F P.a P.recs
abbrev row (j) := (P.D j).paint.bill
abbrev rowHeart (j) := (P.row j).reader.heart
abbrev flatHeart := P.bill.reader.heart

abbrev quorum : P.base.seeds.Map P.bill.seeds :=
  (x.reprise P.pull F m).seeds (head F P.a).eff

namespace Spine

variable {P} (t : Spine P)

abbrev cells := Abacus.mk P.bill.stamp t.ruler
abbrev cellsAt (j) := Abacus.mk (P.row j).stamp (t.wing j)

abbrev whole := (t.cells.roll P.bill).pre P.quorum

/-- Keep cells with a unit of spare yaw; thus positive enough
even for staggered vertical comparisons. -/
def axle : Roll P.scene.seed (Line ℚ t.d) P.flatHeart.C :=
  t.whole.trim fun x => t.whole.live (x.1, x.2 - 1)

abbrev vane (h : P.Fits b n) (j) :
    Roll (yard.box P.scene.seed) (Line ℚ t.d) (P.rowHeart j).C :=
  ((t.cellsAt j).roll (P.row j)).pre (h.parade j)

/-- Sustained part via interlocks. -/
def Flies (h : P.Fits b n) : Prop :=
  ∃ (S : Roll (yard.box P.scene.seed) (Line ℚ t.d) P.flatHeart.C)
    (E : AF P.flatHeart.C (Heart.step P.J P.rowHeart).C),
    Nonempty (Tack t.axle S) ∧ E.Scales 1 ∧ Nonempty (Heart.Coils P.J E S (t.vane h)) ∧
    ∀ v u, S.live v u → ∀ᶠ j in P.J.f, (t.vane h j).live v u

end Spine

class FlightLaw : Prop where
  fly [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Pawn x U F m p} {b n} (h : P.Fits b n) {t : Spine P} :
    t.Tied → t.Flies h

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
