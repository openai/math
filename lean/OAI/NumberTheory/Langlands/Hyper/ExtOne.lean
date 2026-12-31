module

public import OAI.NumberTheory.Langlands.Hyper.Pull

/-!
# First cohomology and Ext
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
  {A B M : Sys k C}

/-- The first Ext group (degree-one part of our roof construction). -/
abbrev ExtOne (J : GrothendieckTopology C) (L A : Sys k C) :=
  ↥((H.gr J L (A.single 0)).piece 1)

abbrev HOne (J : GrothendieckTopology C) (A : Sys k C) := ExtOne J (scalars k C) A

namespace ExtOne

def post (f : A.Hom B) : ExtOne J L A →ₗ[k] ExtOne J L B :=
  (H.post f).restrict (fun _ hx => (H.degree_post f).pres hx)

lemma val_post (f : A.Hom B) (x : ExtOne J L A) : (post f x).val = H.post f x := rfl

def pre [CharZero k] (f : L.Hom M) : ExtOne J M A →ₗ[k] ExtOne J L A :=
  (H.pre f).restrict (fun _ hx => (H.degree_pre f).pres hx)

lemma val_pre [CharZero k] (f : L.Hom M) (x : ExtOne J M A) :
    (pre f x).val = H.pre f x := rfl

def restrict (h : Lifts F K J) : ExtOne J L A →ₗ[k] ExtOne K (L.pull F) (A.pull F) :=
  (H.pull (L := L) (V := A.single 0) h).restrict
    (fun _ hx => (H.degree_pull (L := L) (V := A.single 0) h).pres hx)


lemma val_restrict (h : Lifts F K J) (x : ExtOne J L A) :
    (restrict h x).val = H.pull h x.val := rfl

end ExtOne

def HOne.map {A' : Sys k D} (h : Lifts F K J) (f : (A.pull F).Hom A') :
    HOne J A →ₗ[k] HOne K A' :=
  ExtOne.post f ∘ₗ ExtOne.restrict h

lemma HOne.val_map {A' : Sys k D} (h : Lifts F K J) (f : (A.pull F).Hom A')
    (x : HOne J A) : (map h f x).val = H.post f (H.pull h x.val) := rfl

end OAI.NumberTheory.Langlands.Hyper
