module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sys
public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary

/-!
# First sheaf cohomology over a constant field

API with ModuleCat inputs and Γₘ. We use complexes of presheaves and
strict-left-leg roofs/local resolutions for derived morphisms; see
`OAI.NumberTheory.Langlands.Hyper.H`, `OAI.NumberTheory.Langlands.Hyper.Extn.Boundary`. The field
must have characteristic zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

variable {R : Type} [Field R] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ ModuleCat.{1} R}
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
  {P' : Dᵒᵖ ⥤ ModuleCat.{1} R}

def H1 (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ ModuleCat.{1} R) : Type 2 :=
  Hyper.HOne J (asSys P)
deriving AddCommGroup, Module R

namespace H1

def map (h : Hyper.Lifts F K J) (η : F.op ⋙ P ⟶ P') : H1 J P →ₗ[R] H1 K P' :=
  HOne.map (A := asSys P) h (asHom η)

def post (η : P ⟶ Q) : H1 J P →ₗ[R] H1 J Q := ExtOne.post (asHom η)

lemma post_id (x : H1 J P) : post (𝟙 P) x = x :=
  Subtype.ext (H.post_id (V := (asSys P).single 0) _)

lemma map_id_functor (η : P ⟶ Q) (x : H1 J P) : map Lifts.id η x = post η x :=
  Subtype.ext (congrArg (H.post (J := J) (L := scalars R C) (asHom η))
    (H.pull_id (V := (asSys P).single 0) _))

end H1


/-- Left exact on tests, locally surjective. No sheaf condition needed. -/
structure SES (J : GrothendieckTopology C) (A E B : Cᵒᵖ ⥤ ModuleCat.{1} R) where
  i : A ⟶ E
  p : E ⟶ B
  inj (X) : Function.Injective (appm i X)
  exact (X) (x) : appm p X x = 0 ↔ x ∈ Set.range (appm i X)
  surj {X} (x : VAt B X) : Loc J fun Y f => resm B f x ∈ Set.range (appm p Y)

namespace SES

variable {A E B : Cᵒᵖ ⥤ ModuleCat.{1} R} (e : SES J A E B)

def extn : Extn J (asSys A) (asSys E) (asSys B) where
  i := asHom e.i
  p := asHom e.p
  inj := e.inj
  zero X x := (e.exact X _).mpr ⟨x,rfl⟩
  exact X x := (e.exact X x).mp
  surj x := e.surj x

variable [CharZero R]

def boundary : Γₘ B →ₗ[R] H1 J A :=
  e.extn.boundary ∘ₗ asGlobal.toLinearMap

lemma boundary_zero (x : Γₘ E) : e.boundary (Γₘ.map e.p x) = 0 :=
  e.extn.boundary_zero _ (asGlobal x)
    (fun X a => map_smul (appm e.p X) a.down (x.app X))

lemma natural {A' E' B' : Dᵒᵖ ⥤ ModuleCat.{1} R} (e' : SES K A' E' B')
    (h : Lifts F K J)
    (a : F.op ⋙ A ⟶ A') (r : F.op ⋙ E ⟶ E') (b : F.op ⋙ B ⟶ B')
    (hi : ∀ X x, appm r X (appm e.i _ x) = appm e'.i X (appm a X x))
    (hp : ∀ X x, appm e'.p X (appm r X x) = appm b X (appm e.p _ x))
    (x : Γₘ B) :
    H1.map h a (e.boundary x) = e'.boundary (Γₘ.map b (Γₘ.res F x)) := by
  calc
    _ = ExtOne.post (asHom a)
        ((e.extn.pull h).boundary (L := scalars R D) ((asGlobal x).pull F)) :=
      congrArg (ExtOne.post (asHom a)) (e.extn.restrict_boundary h (asGlobal x))
    _ = e'.extn.boundary (L := scalars R D) ((asHom b).pre ((asGlobal x).pull F)) :=
      (e.extn.pull h).natural e'.extn (asHom a) (asHom r) (asHom b) hi hp _
    _ = e'.extn.boundary (asGlobal (Γₘ.map b (Γₘ.res F x))) :=
      congrArg (e'.extn.boundary (L := scalars R D))
        (Cycle.ext fun X z => map_smul (appm b X) z.down (x.app _))
    _ = _ := rfl

end SES

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
