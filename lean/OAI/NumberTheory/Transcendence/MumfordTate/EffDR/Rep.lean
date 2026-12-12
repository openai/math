module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs

/-!
# Representing algebraic de Rham classes

For cells over an effectively presented field.

* Forms: as finite sums of words `a db₁ ... dbᵣ`, for global regular
  functions `a, bᵢ`. See `repGlobalForms`. On affine schemes all forms
  can be written this way.
* Compute classes on smooth affine cells by cocycles of these forms.
* Even on other cells, represent classes by pullback along a cell map
  inducing an isomorphism to such a calculation (`repHD`).
  This format accommodates, for instance, using ordered affine Čech
  cocycles on a smooth diagram (the Čech diagram itself is a cell).

This is just definitions of the representations.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

/-- Expression for a differential form. List of summands `a d b₁ ... d bᵣ`. -/
abbrev DWords (A : Type*) := List (A × List A)

namespace DWords

variable {A B : Type*}

def eval [Ring B] (f d : A → B) (l : DWords A) : B :=
  (l.map fun (a,bs) ↦ f a * (bs.map d).prod).sum

def Deg (l : DWords A) (n : ℤ) : Prop :=
  ∀ t ∈ l, t.2.length = n

end DWords

section Forms

namespace NForms

variable {R : Type} [CommRing R] (X : SchFT R)

abbrev D (p : X.X) := ((LogFam.ofSFT _).obj X).diff.stalk p

def value {n : ℤ} (x : ((NΓ R).obj (op X)).E n) (p : X.X) : (D X p).Forms :=
  (x.app p ()).val

def eval (l : DWords Γ(X.X, ⊤)) (p : X.X) : (D X p).Forms :=
  l.eval (fun a ↦ (D X p).of (X.X.germOs ⊤ p trivial a))
    (fun a ↦ (D X p).Dx (X.X.germOs ⊤ p trivial a))

end NForms

/-- Write the form as an expression in regular functions. -/
instance repGlobalForms {R : Type} [CommRing R] [ERep R] (X : SchFT R)
    [AGFrame X] (n : ℤ) : ERep (((NΓ R).obj (op X)).E n) :=
  ⟨fun x ↦ FIND l : DWords Γ(X.X, ⊤), l.Deg n ∧ NForms.eval X l = NForms.value X x⟩

end Forms

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

/-! ## Cohomology -/

variable {K : Type} [Field K]

/-- Witness for computing a class on a smooth affine resolution.
We allow any pullback isomorphism in this degree. -/
structure DRRoof (X : Cell (SchFT K)) (n : ℤ) where
  A : SCell K
  smooth : ∀ i, Smooth (A.obj.X i).π
  affine : ∀ i, IsAffine (A.obj.X i).X
  f : A.obj ⟶ X
  bijective : Function.Bijective (Cell.pullD n f)
  z : (A.obj.coh (NΓ K)).E n
  cycle : (A.obj.coh (NΓ K)).Cycle z

namespace DRRoof

variable {X : Cell (SchFT K)} {n : ℤ} (r : DRRoof X n)

/-- Class evaluated by such a witness. -/
def val : X.HD n :=
  (LinearEquiv.ofBijective _ r.bijective).symm
    (r.A.obj.fromForms n ((r.A.obj.coh (NΓ K)).cl r.z))

def terms (i : r.A.obj.ι) :=
  r.z.val i (n - r.A.obj.deg i)

/-- Give the cell and map as usual; one global form per vertex. -/
instance [ERep K] [CellRep X] : ERep (DRRoof X n) :=
  ⟨fun r ↦ getE r.A ∧ₑ getE r.f ∧ₑ getE r.terms⟩

end DRRoof

/-- Representation of de Rham classes. No representation on CD itself. -/
instance repHD [ERep K] (X : Cell (SchFT K)) [CellRep X] (n : ℤ) :
    ERep (X.HD n) :=
  .image DRRoof.val

end OAI.NumberTheory.Transcendence.Effective
