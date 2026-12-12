module

public import OAI.NumberTheory.Transcendence.Geo.Log.Space
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram

/-!
# Subtheories, including form-degree cutoff

Functors on differential spaces. A subcomplex of a sheaf theory,
stable under scalars, gives a sheaf theory and corresponding theories
of sections and of hypercohomology. In particular this applies to
the form-degree cutoff.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.DiffSpace

variable {J : Type*} [Category* J]

namespace TheoryMap

variable {P Q R : Theory}

@[ext] lemma ext {u v : TheoryMap P Q} (h : ∀ A, u.app A = v.app A) : u = v := by
  cases u; cases v; cases funext h; rfl

def id (P : Theory) : TheoryMap P P where
  app _ := .id _
  naturality _ := rfl
  linear s := letI := P.scalar s; Cx.Hom.linear_id

def comp (v : TheoryMap Q R) (u : TheoryMap P Q) : TheoryMap P R where
  app A := (v.app A).comp (u.app A)
  naturality f := by
    rw [← Cx.Hom.comp_assoc, v.naturality, Cx.Hom.comp_assoc, u.naturality, Cx.Hom.comp_assoc]
  linear s := by
    let := P.scalar s
    let := Q.scalar s
    let := R.scalar s
    exact Cx.Hom.Linear.comp (v.linear s) (u.linear s)

@[simp] lemma eval_id (X : J ⥤ DiffSpace) : (id P).eval X = .id _ := rfl

lemma eval_comp (v : TheoryMap Q R) (u : TheoryMap P Q) (X : J ⥤ DiffSpace) :
    (v.comp u).eval X = (v.eval X).comp (u.eval X) := rfl

end TheoryMap

namespace SheafTheory

variable {S T U : SheafTheory}

/-- Map of sheaf theories. -/
structure Hom (S T : SheafTheory) where
  hom : S.data.Hom T.data
  linear {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) :
    letI := S.scalar s
    letI := T.scalar s
    (hom.app A).Linear R

namespace Hom

def id (S : SheafTheory) : S.Hom S where
  hom := .id _
  linear s := letI := S.scalar s; CxSh.Hom.linear_id

def comp (v : T.Hom U) (u : S.Hom T) : S.Hom U where
  hom := v.hom.comp u.hom
  linear s := by
    let := S.scalar s
    let := T.scalar s
    let := U.scalar s
    exact CxSh.Hom.Linear.comp (v.linear s) (u.linear s)

attribute [local irreducible] CxSh.Arrow.onSection CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

def global (u : S.Hom T) : TheoryMap S.global T.global where
  app A := (u.hom.app A).arrow.global
  naturality f := u.hom.global.naturality f.op
  linear {A R} _ s := by
    let := S.scalar s
    let := T.scalar s
    have h : (u.hom.app A).Linear R := u.linear s
    exact h.onSection _

def hyper (u : S.Hom T) : TheoryMap S.hyper T.hyper where
  app A := (u.hom.app A).rg
  naturality f := u.hom.rg.naturality f.op
  linear {A R} _ s := by
    let := S.scalar s
    let := T.scalar s
    have h : (u.hom.app A).Linear R := u.linear s
    exact h.rg

lemma into (u : S.Hom T) : u.hyper.comp S.into = T.into.comp u.global :=
  TheoryMap.ext fun A => congrArg (fun a => Cx.NatX.app a (Opposite.op A))
    u.hom.intoRsections.symm

lemma global_eval (u : S.Hom T) (X : J ⥤ DiffSpace) :
    u.global.eval X = (u.hom.pre X).global := rfl

lemma hyper_eval (u : S.Hom T) (X : J ⥤ DiffSpace) :
    u.hyper.eval X = (u.hom.pre X).rg := rfl

@[simp] lemma global_id : (id S).global = .id _ := TheoryMap.ext fun A =>
  congrArg (fun a => Cx.NatX.app a (Opposite.op A)) (Coeffs.Hom.global_id (A := S.data))

lemma global_comp (v : T.Hom U) (u : S.Hom T) :
    (v.comp u).global = v.global.comp u.global :=
  TheoryMap.ext fun A => congrArg (fun a => Cx.NatX.app a (Opposite.op A))
    (Coeffs.Hom.global_comp v.hom u.hom)

@[simp] lemma hyper_id : (id S).hyper = .id _ :=
  TheoryMap.ext fun _ => CxSh.Hom.rg_id

lemma hyper_comp (v : T.Hom U) (u : S.Hom T) :
    (v.comp u).hyper = v.hyper.comp u.hyper :=
  TheoryMap.ext fun A => CxSh.Hom.rg_comp (v.hom.app A) (u.hom.app A)

end Hom

/-- Subcomplex of a sheaf theory. -/
structure Subtheory (S : SheafTheory) where
  sub : S.data.Subcomplex
  stable {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) :
    letI := S.scalar s
    (sub A).Stable R

namespace Subtheory

lemma sub_injective : Function.Injective (sub (S := S)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : PartialOrder S.Subtheory := .lift sub sub_injective

@[implicit_reducible]
def sh (F : S.Subtheory) : SheafTheory where
  data := F.sub.cx
  scalar {A R} _ s := by
    letI := S.scalar s
    have : (F.sub A).Stable R := F.stable s
    exact inferInstanceAs ((F.sub A).cx.Scalar R)
  semi {A B R L} _ _ {σ s t f} h := by
    let := S.scalar s
    let := S.scalar t
    have : (F.sub B).Stable R := F.stable s
    have : (F.sub A).Stable L := F.stable t
    have h : (S.data.map f).Semilinear σ := S.semi h
    exact h.restrict (F.sub.mapsTo f)

def ι (F : S.Subtheory) : F.sh.Hom S where
  hom := F.sub.ι
  linear {A R} _ s := by
    let := S.scalar s
    have : (F.sub A).Stable R := F.stable s
    exact (F.sub A).linear_ι

variable {F G H : S.Subtheory}

def inclusion (h : F ≤ G) : F.sh.Hom G.sh where
  hom := Coeffs.Subcomplex.inclusion h
  linear {A R} _ s := by
    let := S.scalar s
    have : (F.sub A).Stable R := F.stable s
    have : (G.sub A).Stable R := G.stable s
    exact CxSh.Subcomplex.linear_inclusion (h A)

@[simp] lemma inclusion_refl : inclusion (le_refl F) = .id _ := rfl

@[simp] lemma inclusion_comp (g : G ≤ H) (f : F ≤ G) :
    (inclusion g).comp (inclusion f) = inclusion (f.trans g) := rfl

@[simp] lemma ι_inclusion (h : F ≤ G) : G.ι.comp (inclusion h) = F.ι := rfl

end Subtheory

@[implicit_reducible]
def cut (S : SheafTheory) (p : ℤ) : S.Subtheory where
  sub := S.data.cut p
  stable {A R} _ s := letI := S.scalar s; inferInstanceAs (((S.data.obj A).cut p).Stable R)

lemma cut_antitone (S : SheafTheory) : Antitone S.cut :=
  fun _ _ h => Coeffs.cut.antitone h

end SheafTheory

end OAI.NumberTheory.Transcendence.DiffSpace
