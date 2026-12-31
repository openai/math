module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost

/-!
# The upstairs city
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab Mint WT
variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {a l : ℕ}

variable (E : A.Edition σ) (H : A.Heat)
section
variable {q} (h : Eon.Valid q S a) (i : R.I) (k : 1 ≤ q.l) (α : Type) [Finite α]

@[instance_reducible]
def overStreet : Street E (h.reed i α) (H.M.lug.node h i k α) where
  cells := Σ X : A.Cell (h.layer i α), X.Over H.M
  val := Sigma.fst
  win X := ⟨_, (X.2.projToTwist_equivariant (h.reed i α) (.down _) k).map⟩

abbrev overPost := (overStreet E H h i k α).post

end

variable (i : R.I) (a : ℕ) (k : 1 ≤ l) (α : Type) [Finite α]
@[instance_reducible]
def overTown : Annual E i α (H.M.lug.reel i a k α) where
  z y := overStreet E H y.2.1 i (k.trans y.2.2) α

abbrev overCity := (overTown E H i a k α).city

abbrev overLit := (overTown E H i a k α).lit
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
