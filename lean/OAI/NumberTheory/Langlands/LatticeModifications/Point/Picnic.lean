module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Potluck
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast.Stew
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Paid

/-!
# From potluck to roast

Vertical preparation; now on the pose space. Everything is in
physical units after roasting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall AG Insertion

variable {R : Roster} {S : Shape R} {O : Layer S}
    {M : Farm O} {X J : Type*}

abbrev Queue (M : Farm O) (X : Type*) := VDivR M.param → X → ℝ

def Potluck.roast (p : Potluck M J) (D : Set X) (fee : Queue M X) : Roast X (Option J) where
  E := D
  top := fee p.peak
  tip d x := (p.tip d).map fun v => fee v x

/-- Discount on warranted worth. -/
def discount (j : ℕ) (δ : ℝ) : ℝ := (1-δ-δ^2)^j / (1+2*δ)

variable [TopologicalSpace X]
    {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

structure PaidTip (w : Ward M X) (P : Surface X A) (D : Set X) (cap : ℝ) : Prop where
  ready : w.Ready D
  attests : w.Attests D
  rich : P.Rich D
  paid : w.PaidUpThrough P D (cap • VDivR.scalar _)

def feastWard (C : M.Crop) (t σ : ℝ) (fee : Queue M X) (L : EPicR M.special.gd) :
    Ward M X := ⟨C,t,L,σ,fee⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point
