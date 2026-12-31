module

public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.AF.SubVia

/-!
# Frames for transporting from sequences to the ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

/--
Represent an ultralimit object by a raw sequence, without requiring definitional
equality with the default representatives. Useful for biproducts, etc.
-/
structure Console (X : P.cat) (x : ∀ i, C i) where
  A : P.Seq
  peak : IsoA (P.q A) X
  side : ∀ i, IsoA (P.eval i A) (x i)

/-- Console on default representatives. -/
def unitConsole (X : P.cat) : P.Console X X.rep where
  A := P.repr X
  peak := IsoA.refl X
  side i := IsoA.refl (X.rep i)

namespace Console

variable {P} {X Y Z : P.cat} {x y z : ∀ i, C i} (a : P.Console X x) (b : P.Console Y y)

/-- Arrow comes from common raw presentation. -/
def Sends (f : ∀ i, Mor (x i) (y i)) (g : Mor X Y) : Prop :=
  ∃ h : Mor a.A b.A, P.q.Carries a.peak b.peak h g ∧
    ∀ i, (P.eval i).Carries (a.side i) (b.side i) h (f i)

def rawTake (p : ∀ i, Sb (x i)) : Sb a.A :=
  P.seqSub _ (fun i => (a.side i).sub.symm (p i))

/-- Transport a sequence of cuts. -/
def take (p : ∀ i, Sb (x i)) : Sb X :=
  P.q.subVia a.peak (a.rawTake p)

end Console
end OAI.NumberTheory.Langlands.ULPlan
