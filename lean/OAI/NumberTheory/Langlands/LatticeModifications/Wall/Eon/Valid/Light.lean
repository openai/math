module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.District
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Blank
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Tin

/-!
# Lighting the palette over a district.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape _root_.CategoryTheory AG Space

namespace Eon.Valid

variable {R : Roster} {S : Shape R} {D : Setting R} {a : ℕ} {q : Eon}
  (h : q.Valid S a) (i : R.I) {α : Type}

def Shines (x : D.Dye α) (p : Scan D (h.reed i α)) : Prop :=
  ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p], IsField A →
    ∀ (b : Badge S A) (z), h.Named i b z →
      ∀ d c t, palette.Picked (p.pick b.inspector d) z c ↔
        b.sector i t = x.mass ∧ d ∈ x.hit c

/-- Select the sector `x.mass` and plaques in `x` if possible;
unspecified when these tests are not possible. -/
def light [ReelBase R] (x : D.Dye α) : Scan D (h.reed i α) :=
  letI : Nonempty (Scan D (h.reed i α)) :=
    Lamp.Blank.nonempty _ (ReelBase.clear h i).colorable D
  Classical.epsilon (h.Shines i x)

/-- Dye has separated (possibly non-small) clopen labels in this district. -/
abbrev Clear (_h : q.Valid S a) (x : D.Dye α) :=
  x.Clear (R.keystone q.t) (R.border a)

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
