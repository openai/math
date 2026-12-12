module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Frame
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Scheme data

Representations (`ERep` instances) and tasks for effective algebraic geometry.
The basic idea: describe sets of local points by coherent formulas.

* `schemeData X` is our implementation of giving a scheme by equations.
  We work universally over arbitrary noetherian rings, but of course for
  actual computation one needs a representation of coefficients in the
  base ring (e.g., `ℤ`, `ℚ`, or a number field).
* `getE f` describes a morphism by equations.
* Likewise for an open or closed subscheme, or a regular function.
  (None of these include data of the ambient scheme(s).)

These are tasks; `Can` of a task means a program exists, and `Can` of an
arrow `A ⟶ₑ B` means B computable given A.

Instances such as for `ERep X.X.Opens` should be used with the indicated
syntactic form (so Lean can infer X). Beware multiple `SFT`'s with the same
underlying scheme or other definitional ambiguities; explicit versions are
available (like `openData`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective
open AGFrame

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

namespace AGFrame

variable (X : SchFT R) [AGFrame X]

def onOpen (U : X.X.Opens) : PP.Pred R (Vars X) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧ names a x ∧ x.support ∈ U

def onClosed (I : X.X.IdealSheafData) : PP.Pred R (Vars X) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧ names a x ∧
    x ∈ Set.range I.subschemeι.pt

def regGraph (U : X.X.Opens) (f : X.X.Raw) : PP.Pred R (Vars X ⊕ Unit) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧ names (a ∘ Sum.inl) x ∧
    x.support ∈ U ∧ x.eval f = a (.inr ())

def point (x : X.X.pt A) : PP.Pred A (Vars X) :=
  fun _ _ _ ρ a => names a (x.map ρ)

/-- Graph on names, typically used for a morphism over a map of bases. -/
def mapGraph (Y : SchFT S) [AGFrame Y] (f : X.X ⟶ Y.X) :
    PP.Pred R (Vars X ⊕ Vars Y) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧
    names (a ∘ Sum.inl) x ∧ names (a ∘ Sum.inr) (f.pt x)

end AGFrame

variable [ERep R]

/-- Produce a coherent formula for a predicate. -/
def epp {ι : Type} [ERep ι] (p : PP.Pred R ι) : ETask :=
  FIND e, PP.Codes e p

instance repDSch : ERep (DSch R) :=
  ⟨fun X => getE (arity X.obj) ∧ₑ epp (AGFrame.ker X.obj)⟩

variable (X Y : SchFT R) [AGFrame X] [AGFrame Y]

/-- Data of a scheme: arity of its frame, and the kernel predicate of its frame.
Does not include base ring data. -/
def schemeData : ETask := getE (display X)

instance repSchHom : ERep (X ⟶ Y) :=
  ⟨fun f => epp (AGFrame.graph f)⟩

instance repSchIso : ERep (X ≅ Y) := .via Iso.hom

/-! ### Subschemes, functions -/

instance repOpens : ERep (no_index X.X).Opens :=
  ⟨fun U => epp (onOpen X U)⟩

instance repIdeal : ERep (no_index X.X).IdealSheafData :=
  ⟨fun I => epp (onClosed X I)⟩

/-- Data of a raw function on an open, up to agreement on that open.
For regular functions; ignores all values outside the open. -/
def regData (U : X.X.Opens) (r : X.X.Raw) : ETask := epp (regGraph X U r)

instance repSection (U : X.X.Opens) : ERep Γ(no_index X.X, U) :=
  ⟨fun f => regData X U (X.X.rawOf U f)⟩

/-- Same as `getE U` but with the ambient scheme made explicit. -/
abbrev openData (U : X.X.Opens) : ETask := getE U

/-- Same as `getE I` but with the ambient scheme made explicit. -/
abbrev idealData (I : X.X.IdealSheafData) : ETask := getE I

/-- Same as `getE f` but with the ambient scheme made explicit. -/
abbrev secData (U : X.X.Opens) (f : Γ(X.X, U)) : ETask := getE f

/-! ### Change of base -/

/-- Data of a morphism between schemes over different bases. Does not include
the base map, which in applications should be given separately (see `repSpHom`). -/
def mapData (Z : SchFT S) [AGFrame Z] (f : X.X ⟶ Z.X) : ETask :=
  epp (mapGraph X Z f)

instance repCart (u : Sp R ⟶ Sp S) (Z : SchFT S) [AGFrame Z] :
    ERep (SFT.Cart u X Z) :=
  ⟨fun a => mapData X Z a.hom⟩

instance repSpHom [ERep S] : ERep (Sp R ⟶ Sp S) :=
  .via fun u => ⇑(Sp.pre u)

/-- Data of a point; does not include the base point. -/
def ptData [ERep A] (x : X.X.pt A) : ETask :=
  epp (AGFrame.point X x)

end OAI.NumberTheory.Transcendence.Effective
