module

public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! # Meaning of the Line representation

Explicit Mathlib comparison, to facilitate audit of the headline statements.

A line is interpreted as a sheaf of modules (`X.Modules` in Mathlib), with each stalk
identified with a copy of the stalk of the structure sheaf as module
(by a different basis at each point). This uses `modFunctor` from Transcendence,
part of a categorical equivalence.

The bridge below spells out:

* These are invertible sheaves, i.e. locally isomorphic to the structure sheaf
  (using restrictions to opens as over-sites), and this is exhaustive up to iso.
* Isomorphism is what it should be.
* A raw section is regular iff it corresponds to a section.
* 1, tensor product and pullback.

In particular, all invertible sheaves are covered. There is no need to rely
on particular presentations of line bundles by e.g. divisors or
linear combinations of embeddings.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

namespace Bridge

abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

def trivialization (L : X.Line) (x : X) :
    (sheaf L).presheaf.stalk x ≃ₗ[X.Os x] X.Os x :=
  X.modStalk L.toMod x

def eval (L : X.Line) {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    X.Os x :=
  trivialization L x ((sheaf L).presheaf.germ U x hx s)

/-- The stalk isomorphisms are multiplication by the given units, in our bases. -/
def MulBy {L K : X.Line} (e : sheaf L ≅ sheaf K) (u : X.Rawˣ) : Prop :=
  ∀ (x : X) (a : (sheaf L).presheaf.stalk x),
    trivialization K x
      ((TopCat.Presheaf.stalkFunctor _ x).map e.hom.mapPresheaf a) =
        u.val x * trivialization L x a

abbrev presheaf (M : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := M.val

open MonoidalCategory in
def tensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf M ⊗ presheaf N :)

end Bridge

open Bridge

structure LineMeaning : Prop where
  cover {X : Scheme.{0}} (N : X.Modules) :
    (∃ L : X.Line, Nonempty (sheaf L ≅ N)) ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty (SheafOfModules.over N U ≅ SheafOfModules.unit _)
  iso {X : Scheme.{0}} (L K : X.Line) :
    L.Isomorphic K ↔ Nonempty (sheaf L ≅ sheaf K)
  section_iff {X : Scheme.{0}} (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x
  one (X : Scheme.{0}) :
    Nonempty (sheaf (1 : X.Line) ≅ SheafOfModules.unit X.ringCatSheaf)
  tensor {X : Scheme.{0}} (L K : X.Line) :
    Nonempty (sheaf (L * K) ≅ Bridge.tensor (sheaf L) (sheaf K))
  unitOpen {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (hs : L.Reg s) (x : X) :
    x ∈ X.unitOpen s ↔ IsUnit (s x)
  at_iff {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (x : X) :
    L.RegAt x s ↔ ∃ U : X.Opens, x ∈ U ∧ L.RegOn U s
  from_unit {X : Scheme.{0}} (L K : X.Line) (u : X.Rawˣ) (hu : (K / L).Reg (u : X.Raw)) :
    ∃ e : sheaf L ≅ sheaf K, MulBy e u
  to_unit {X : Scheme.{0}} (L K : X.Line) (e : sheaf L ≅ sheaf K) :
    ∃ u : X.Rawˣ, (K / L).Reg (u : X.Raw) ∧ MulBy e u
  pullback {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Y.Line) :
    ∃ e : (Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (f.lineMap L),
      ∀ (U : Y.Opens) (s : Γ(sheaf L, U)) (x : X) (hx : f x ∈ U),
        eval (f.lineMap L) (U := f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U s) x hx =
            f.stalkMap x (eval L s (f x) hx)

end OAI.NumberTheory.Vojta.Geometry
