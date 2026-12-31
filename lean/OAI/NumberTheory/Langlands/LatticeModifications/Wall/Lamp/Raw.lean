module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmithCell

/-!
# Raw atlas maps of an arch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Portico
variable {R : Roster} {S S' : Shape R}

section
variable {L : Layer S} {L' : Layer S'} {T : Trait S} {T' : Trait S'}
  {M : Model L T} {U : Space R.k} {src : U ⟶ M.space}

def rawLeft (P : Arch M L' T' src) :
    GD.Map (M.foyer src) (S.gd L.level) (M.gate src ≫ M.special.base) :=
  P.roof.forget.trans M.special.baseMap

def rawRight (P : Arch M L' T' src) :=
  P.spMap.trans P.recipient.special.baseMap
end

section
variable {l m : ℕ} {L' : Layer S'} {T : Trait S} {T' : Trait S'}
  {M : Model (.plain S l) T}

/-- Stamp over the spooled model at a higher level. -/
def spooled (D : Drape M) (k : l ≤ m) : EStamp (M.atop k).special.gd :=
  D.stamp.pull (M.stem k).special.gdMap

def bead (D : Drape M) {k : l ≤ m}
    {U : Space R.k} {src : U ⟶ (M.atop k).space}
    (P : Arch (M.atop k) L' T' src) : EStamp ((M.atop k).foyer src) :=
  (spooled D k).pull P.roof.forget

end

/-- The partner's ordnance with labels matched. -/
abbrev mate (A : Ordnance S) (B : Ordnance S') : Ordnance S' := { B with D := A.D }
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
