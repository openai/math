module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Curtain
public import OAI.NumberTheory.Langlands.DG.StableDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

variable (S : Type) [SmallCategory S] [Preadditive S] [Linear ℚ S]

/-- One side of a joint operation: shape, actions, positive domain. -/
structure Aisle where
  X : Type
  [cat : SmallCategory X]
  [pre : Preadditive X]
  [lin : Linear ℚ X]
  K : Shape
  curtain : Curtain X K
  d : S → X → Prop

attribute [instance] Aisle.cat Aisle.pre Aisle.lin

structure Rack where
  x : Aisle S
  y : Aisle S

variable {S}

/-- Diagram on a cpx shape observed on generating vertices. -/
@[instance_reducible]
def atGens (D : DGCat.{0}) : Enh (cpx S) D ⥤ (S ⥤ D.Obj) :=
  underlying (cpx S) D ⋙ (Functor.whiskeringLeft _ _ _).obj (cpx.ι S)

namespace Aisle

variable (r : Aisle S)

def Valid : Prop :=
  Wide r.d ∧
  ∃ l, r.curtain.High l ∧ ∀ s, ∀ᶠ x in l, r.d s x

abbrev Pack (D : DGCat.{0}) := Enh (cpx S) (r.K ⤇ D)

@[instance_reducible]
def glance (D : DGCat.{0}) : r.Pack D ⥤ Pad r.d ⥤ D.Obj :=
  atGens _ ⋙ Pad.render _ (r.curtain.view D)

end Aisle

namespace Rack

open scoped ZeroObject

variable (r : Rack S)

def Valid : Prop := r.x.Valid ∧ r.y.Valid

abbrev trip := Trip r.x.d r.y.d

abbrev pair (D : DGCat.{0}) := r.x.K ⤇ r.y.K ⤇ D

abbrev Pack (D : DGCat.{0}) := Enh (cpx S) (r.pair D)

/-- Pass from x-positive data to joint positive data. Useful for one-sided lifts. -/
@[instance_reducible]
def reify (D : DGCat.{0}) :
    (Pad r.x.d ⥤ Diag r.y.K D) ⥤ r.trip ⥤ D.Obj :=
  Pad.render _ (r.y.curtain.view D)

@[instance_reducible]
def glance (D : DGCat.{0}) : r.Pack D ⥤ r.trip ⥤ D.Obj :=
  r.x.glance _ ⋙ r.reify D

def Possible {D : DGCat.{0}} (f : r.trip ⥤ D.Obj) : Prop :=
  ∃ F, Nonempty ((r.glance D).obj F ≅ f)

/-- Chosen pack. -/
def rep {D : DGCat.{0}} [Stable D] (f : r.trip ⥤ D.Obj) : r.Pack D :=
  letI : Nonempty (r.Pack D) := ⟨0⟩
  Classical.epsilon fun F => Nonempty ((r.glance D).obj F ≅ f)

def swap : Rack S := ⟨r.y, r.x⟩

end Rack

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
