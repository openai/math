module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Ward
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop

/-!
# Exact valuation through a cap
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
  {M : Farm O} {X : Type*} {w : Ward M X} {D : Set X}

/-- The fee table up to pointwise approximation comes from touches. -/
def Attests (w : Ward M X) (D : Set X) : Prop :=
  ∀ x ∈ D, (fun d => w.fee d x) ∈
    closure (Set.range fun y : M.param.Touch => fun d => w.depth * y.eval d)

variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A}

/-- Exact rank through a cap (weak fees in the row box). -/
def PaidUpThrough (w : Ward M X) (P : Surface X A) (D : Set X)
    (cap : VDivR M.param) : Prop :=
  ∀ d, w.polar d ∈ M.special.gd.weak →
    (∀ i, (w.C.row i).eval d ∈ Set.Icc 0 ((w.C.row i).eval cap)) →
    rk (w.tab P D d) = w.σ * w.C.delta w.depth w.L 0 d

end OAI.NumberTheory.Langlands.LatticeModifications.Ward
