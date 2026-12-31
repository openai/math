module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inclusion
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Marked positivity criterion for both testers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply

variable {I : Type} {M : Machine I}

lemma Glint.relax {s : Station I} {m} {p : Sheet M.N Idle}
    (g : Glint s m p) : GlintL s m p :=
  ⟨⟨g.toMeter.toWide.relax,g.regular,g.badge,g.mass⟩,g.white,
    g.term.mono fun _ t j => g.white.nonneg.trans (t j).2.1⟩

namespace Stock

variable (S : Stock M) [Serre.Available.{0}]

def BrightL : Prop :=
  ∀ {m p}, GlintL S.s m p → (S.U.ranked _).ok (S.v.obj p.box)

/-- Positivity at all broad glinting contexts with marker-normalized spectator
budget. -/
def MarkedPositive {n} (X : Board M Idle n) : Prop :=
  ∀ {m u r}, HasMass S.s m u.box r →
    (∀ v, GlintL S.s m (u * X.obj v)) →
      S.reader.Exact (X.wl u)

end Stock

/-- Interior limiting total width in *every* color permits evaluation, no
from-above requirement on the context or test packet. -/
def Inside (F : Face) (x : Col → ℚ) :=
  ∀ c ∈ F, 0 < x c

class InspectLaw : Prop where
  bright {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) (π) :
    (stock P π).BrightL
  final {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) (π)
    (pre : Sheet P.M.N Idle) {n} (X : Board P.M Idle n) {r r'}
    (ctx : BroadL P.M (stock P π).s r pre)
    (broad : ∀ v, BroadL P.M (stock P π).s r' (X.obj v))
    (fresh : ∀ v, Fresh P.U pre.box (X.obj v).box)
    (inside : ∀ v, Inside P.F (pre.tag.width + (X.obj v).tag.width))
    (pass : (stock P π).MarkedPositive X) :
    P.bill.reader.Exact (X.wl (P.bill.stamp.sheet _ * pre))

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
