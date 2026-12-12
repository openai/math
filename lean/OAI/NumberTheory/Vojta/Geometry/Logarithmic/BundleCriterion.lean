module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Coordinates
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.ParameterProduct
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf

/-! # Semantic certificate: boundaries and canonical bundles

For brevity we package for smooth proper integral varieties over
characteristic zero fields, as needed in statements A, B and C.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}}

/-- Standard realization of a line as an invertible sheaf. -/
abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

/-- Free locally, rank n: local sections forming stalkwise bases. -/
def LocFree (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (X.Os y) (M.presheaf.stalk y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Exterior product: alternating map of module sheaves. -/
@[ext]
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExterior (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehler {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

/-- For a line L: I is an effective Cartier divisor with corresponding line L, i.e.,
L has a section whose zero scheme is I and whose germ is
a nonzerodivisor everywhere in a stalk frame. -/
def IsDivisorLine (I : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ s : Γ(L, ⊤), ∀ x, ∃ e : L.presheaf.stalk x ≃ₗ[X.Os x] X.Os x,
    let a := e (L.presheaf.germ ⊤ x trivial s)
    I.stalk x = Ideal.span {a} ∧ a ∈ nonZeroDivisors (X.Os x)

variable {k : Type} [Field k]

/-- Conclusions over integral schemes proper over a field of characteristic zero. -/
structure Facts (π : X ⟶ Sp k) : Prop where
  snc (D : Set X) : SNC π D ↔ Smooth π ∧ IsClosed D ∧ ParameterSNC (boundaryIdeal D)
  nc [Smooth π] (D : Set X) : NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D)
  sncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support
  ncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support
  coordinates (D : Set X) :
    (NC π D ↔ EtaleLocallyCrossing π D) ∧
      (SNC π D ↔ ZariskiLocallyCrossing π D)
  geometric [Smooth π] {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      {X' : Scheme.{0}} {p : X' ⟶ X} {π' : X' ⟶ Sp K} :
    IsPullback p π' π (Sp.map (algebraMap k K)) →
    (∀ D, NC π D ↔ NC π' (p ⁻¹' D)) ∧
      ∀ I : X.IdealSheafData, ParameterNC I ↔ ParameterNC (I.comap p)
  subset (D : Set X) : SNC π D → NC π D
  empty [Smooth π] : SNC π ∅ ∧ (logCanonical π ∅).Isomorphic (canonical π)
  divisor (D : Set X) : NC π D →
    ((boundaryIdeal D).support : Set X) = D ∧
    IsReduced (boundaryIdeal D).subscheme ∧
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D))
  canonical [Smooth π] :
    ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧ IsKaehler π M ∧ LocFree M n ∧
      IsExterior M (sheaf (canonical π)) n

end BoundaryProperties

def LogMeaning : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π], BoundaryProperties.Facts π

end OAI.NumberTheory.Vojta.Geometry
