module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-!
# A scene for classical tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

abbrev FieldOver.W {G : Ground} (F : FieldOver G) := WittVector G.p (unitBall F.K)
abbrev FieldOver.Frame {G : Ground} (F : FieldOver G) := Witt.Frame G.p F.K

variable {R : Roster}

@[ext]
structure Scene (S : Shape R) (F : FieldOver R.toGround) where
  tag : S.Panel → Tag R.p F.K

namespace Scene

variable {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

def tags (i : R.I) : Tags (S.profile i) F.W F.Frame :=
  Tags.ofTag _ R.σ fun j => C.tag ⟨i,j⟩

abbrev Strings := (i : R.I) → (C.tags i).String

/-- A classical site with label type `L`. For marked interpretations
one specifies a map from `L` to the Stone space. -/
abbrev Site (L : Type) := C.Strings × L

abbrev Framed := (i : R.I) → (C.tags i).Framed

variable {C}

def Framed.strings (x : C.Framed) : C.Strings := fun i => (x i).string

variable (S F)

def residual : Scene S F := ⟨fun _ => Tag.residual R.p F.K⟩

def standard (q : S.Panel → unitBall F.K) (hq : ∀ i, ‖q i‖ < 1) : Scene S F :=
  ⟨fun i => Tag.standard R.p (q i) (hq i)⟩

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
