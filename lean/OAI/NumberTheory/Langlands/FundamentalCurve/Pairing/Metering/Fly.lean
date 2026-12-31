module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stripes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Banners
public import OAI.NumberTheory.Langlands.OrdersVisible

/-!
# Criterion on ordinary setups
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open CategoryTheory Forms Sites Filter Topology HeckeLFunctions HeckeLFunctions.Lift

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}

variable {V : Type} {D : Display k}
  (U : Setup D V) (y : D.Obj (Opposite.op (K.A (K.ord n))))

/-- Underlying geometry for detector flights. -/
structure Airfield : Prop where
  reach (X : D.Test) : Nonempty (X ⟶ ⟨_,y⟩)
  row (p) : ∃ f : (⟨_,y⟩ : D.Test) ⟶ ⟨_,y⟩,
    coeff (baseMap f) = (K.g.stage _).rowMap p
  noBills : ¬ (U.dec ⟨_,y⟩).unitBills
  banner : ∃ C, (U.dec ⟨_,y⟩).ApprovedBy C ∧ K.g.Banner K.s C
  visible (t) : ∃ C : Set K.G.Z, IsCompact C ∧
    ∀ p : K.Pose n, (∀ i j, i ≠ j → p i / p j ∉ C) →
    U.ord.Visible ⟨_,y⟩ (K.g.read p) t

/-- Physical detection criterion. -/
def Flies (m : Metering K) (n : ℕ) : Prop :=
  ∀ {V D} [AddCommGroup V] [Module ℝ V] [Lattice V] [IsOrderedAddMonoid V]
    [IsOrderedModule ℝ V] [IsSite D]
    (U : Setup D V) (y : D.Obj (Opposite.op (K.A (K.ord n)))) [U.Good],
    Airfield (K := K) (n := n) U y →
    Nonempty ((K.g.stage (K.ord n).c).Mill y) →
    m.Enforces (n := n) U y

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
