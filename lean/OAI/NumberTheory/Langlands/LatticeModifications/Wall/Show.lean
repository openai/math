module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point

/-!
# Showing a label window
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R} {D : Setting R}

namespace Screen

/-- Distinguish the window at one mark. -/
def Exhibits (X : Screen D S) (b : Badge S R.home) (U : Set D.D) : Prop :=
  ∀ d d', X.reading.pick b.inspector d = X.reading.pick b.inspector d' →
    (d ∈ D.plaques.extend U ↔ d' ∈ D.plaques.extend U)

/-- Unramified refinement of observations. -/
structure Move (X Y : Screen D S) where
  map : Y.toLayer.Map X.toLayer
  unit : map.e = 1
  reads : map.Reads Y.reading X.reading

namespace Move

def refl (X : Screen D S) : Move X X :=
  ⟨.refl _,rfl,.refl _⟩

variable {X Y Z : Screen D S}

def trans (f : Move X Y) (g : Move Y Z) : Move X Z :=
  ⟨g.map.trans f.map,by simp [f.unit,g.unit],g.reads.trans f.reads⟩

end Move

instance : Preorder (Screen D S) where
  le X Y := Nonempty (Move X Y)
  le_refl X := ⟨.refl X⟩
  le_trans _ _ _ := Nonempty.map2 Move.trans

variable {X Y : Screen D S}

lemma le_iff : X ≤ Y ↔ Nonempty (Move X Y) := Iff.rfl

lemma level_le (h : X ≤ Y) : X.level ≤ Y.level := by
  obtain ⟨f⟩ := h
  exact_mod_cast f.map.le

lemma Exhibits.mono {b U} (h : X.Exhibits b U) (le : X ≤ Y) :
    Y.Exhibits b U := by
  obtain ⟨f⟩ := le
  intro d d' e
  exact h d d' (by rw [← f.reads, ← f.reads,e])

end Screen

/-- Basic supply of observations and unramified refinements. -/
class ScreenAPI (R : Roster) : Prop where
  any (D : Setting R) (S : Shape R) :
    ∃ X : Screen D S, X.Valid
  exhibit {D : Setting R} {S : Shape R} (b : Badge S R.home) {U : Set D.D}
      (h : U ∈ D.plaques.large) :
    ∃ X : Screen D S, X.Valid ∧ X.Exhibits b U
  join {D : Setting R} {S : Shape R} {X Y : Screen D S} :
    X.Valid → Y.Valid → ∃ Z : Screen D S, Z.Valid ∧ X ≤ Z ∧ Y ≤ Z
  raise {D : Setting R} {S : Shape R} {X : Screen D S} {l : ℕ} :
    X.Valid → X.level ≤ l → ∃ Y : Screen D S, Y.Valid ∧ X ≤ Y ∧ Y.level = l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
