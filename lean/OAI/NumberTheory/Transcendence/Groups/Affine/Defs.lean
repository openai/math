module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.FunProp

/-!
# Affine algebraic sets in a fixed ambient field: definitions

This file houses definitions about affine algebraic sets with complex coordinates and fields
of definition inside ℂ, in particular for affine algebraic groups.

* A `Preaffine` space `X` is a set equipped with a subalgebra of functions `X → ℂ`, the
  **regular** functions. Affine spaces, invertible matrices, affine varieties in these, and
  even arbitrary subsets of these, are preaffine. On a subset we always give functions
  restricting from the ambient, even for non-closed subsets (unless the subset appears
  via a separate type, e.g. `GL`). This is not a quasi-affine space convention.
* An `Affine` space is one of the form "complex points of an affine variety of finite type".
  Specifically, its regular functions form a finitely generated ℂ-algebra; the space consists
  exactly of all ℂ-points of this algebra, its coordinate ring. This concrete model works
  directly with matrices, subspaces, products and subsets.
* `Regular f`: morphism, i.e. preserves regular functions by pullback.
* `ZClosed s`, `zClosure s`, etc.: Zariski topology via the regular functions.
  Explicit topology argument, no global instance.
* We usually work inside a space (like `GL`) equipped with a ℚ-form. We encode this via
  `HasSigma`, an action of the automorphism group of ℂ, and `RationalFrame`, a predicate
  asserting that the coordinate ring has generators over ℚ (equivariant functions).
  These live on the ambient space and not on subsets. Given `K` a field with embedding in ℂ,
  we have `DefinedOver K s`, i.e. stable under automorphisms over `K`,
  `zClosureOver K s`: closure including such conjugates, and
  `rcoords K s`, the coordinate ring over `K` (functions equivariant for automorphisms over `K`).
  By descent these agree with the concrete descriptions via polynomial equations over `K`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Matrix

/-! ## Preaffine spaces -/

/-- A type with an algebra of functions ("coordinates" or "regular functions").

This is structure, just like a topology; we don't assume by default that coordinates
separate points, or that this algebra is finitely generated. For affine algebraic sets
we will have these conditions and more (`Affine`). -/
class Preaffine (X : Type) where
  /-- The algebra of coordinates. For `f : coords X`, evaluate as `f.val x`. -/
  coords (X) : Subalgebra ℂ (X → ℂ)

export Preaffine (coords)

/-- The algebra point associated to a point. -/
def point {X : Type} [Preaffine X] (x : X) : coords X →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (coords X).val

/-- Affineness: the space is an affine variety (here allowing reducible), identified by
its coordinate algebra. -/
class Affine (X : Type) [Preaffine X] : Prop where
  /-- Coordinate algebra finitely generated. -/
  fg (X) : (coords X).FG
  /-- The points are in bijection with the algebra points. -/
  bijective_point (X) : Function.Bijective (@point X _)

/-- A map is regular if pullback preserves coordinates.
In particular a scalar-valued map is regular iff it belongs to the coordinate algebra. -/
@[fun_prop]
def Regular {X Y : Type} [Preaffine X] [Preaffine Y] (f : X → Y) : Prop :=
  ∀ ⦃g : Y → ℂ⦄, g ∈ coords Y → g ∘ f ∈ coords X

/-- Composition of ℂ-valued functions with any fixed function, as algebra hom. -/
def functionPull {X Y : Type} (f : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x))

/-- Pullback of coordinates. -/
def Regular.pull {X Y : Type} [Preaffine X] [Preaffine Y]
    {f : X → Y} (hf : Regular f) : coords Y →ₐ[ℂ] coords X :=
  ((functionPull f).comp (coords Y).val).codRestrict (coords X) fun g => hf g.prop

/-! ## Standard preaffine structures -/

instance : Preaffine ℂ where
  coords := Algebra.adjoin ℂ {(id : ℂ → ℂ)}

instance {X Y : Type} [Preaffine X] [Preaffine Y] : Preaffine (X × Y) where
  coords := (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd)

instance {ι : Type} {X : ι → Type} [∀ i, Preaffine (X i)] : Preaffine (∀ i, X i) where
  coords := ⨆ i : ι, (coords (X i)).map (functionPull (fun x => x i))

instance {m n X : Type} [Preaffine X] : Preaffine (Matrix m n X) :=
  inferInstanceAs (Preaffine (m → n → X))

/-- Induced structure: the coordinates are precisely the pullbacks. -/
@[implicit_reducible]
def Preaffine.induced {X Y : Type} [Preaffine Y] (f : X → Y) : Preaffine X where
  coords := (coords Y).map (functionPull f)

instance {X : Type} [Preaffine X] {p : X → Prop} : Preaffine (Subtype p) :=
  .induced Subtype.val

/-- Units have coordinates both from the element and its inverse; in particular we model
the general linear group as pairs of matrices inverse to one another. -/
instance {X : Type} [Monoid X] [Preaffine X] : Preaffine Xˣ :=
  .induced fun (u : Xˣ) => ((u : X), (↑(u⁻¹) : X))

/-! ## Zariski topology and dimension -/

/-- The topology defined by coordinates: generated by the principal opens. -/
@[implicit_reducible]
def zariski (X : Type) [Preaffine X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (fun f : coords X => {x | f.val x ≠ 0}))

section

variable {X : Type} [Preaffine X]

/-- Zariski closed. -/
def ZClosed (s : Set X) : Prop := @IsClosed X (zariski X) s

/-- Zariski open. -/
def ZOpen (s : Set X) : Prop := @IsOpen X (zariski X) s

/-- Zariski constructible (intended for Noetherian spaces). -/
def ZConstructible (s : Set X) : Prop := @Topology.IsConstructible X (zariski X) s

/-- Zariski closure. -/
def zClosure (s : Set X) : Set X := @closure X (zariski X) s

/-- Irreducible for the Zariski topology. -/
def ZIrreducible (s : Set X) : Prop := @IsIrreducible X (zariski X) s

/-- Connected for the Zariski topology. -/
def ZConnected (s : Set X) : Prop := @IsConnected X (zariski X) s

/-- Dimension (of the Zariski closure), in terms of transcendence degree;
intended for affine varieties. This returns 0 on the empty set. -/
def zdim (s : Set X) : ℕ := (Algebra.trdeg ℂ (coords s)).toNat

end

/-! ## Fields of definition -/

/-- Field automorphisms of ℂ. -/
abbrev GalC := ℂ ≃+* ℂ

/-- Action of field automorphisms. -/
class HasSigma (X : Type) where
  /-- The action. -/
  twist : GalC → X → X
  twist_refl (x : X) : twist (.refl _) x = x
  twist_trans (σ τ : GalC) (x : X) : twist (σ.trans τ) x = twist τ (twist σ x)

export HasSigma (twist twist_refl twist_trans)

instance : HasSigma ℂ where
  twist σ x := σ x
  twist_refl _ := rfl
  twist_trans _ _ _ := rfl

instance {X Y : Type} [HasSigma X] [HasSigma Y] : HasSigma (X × Y) where
  twist σ p := (twist σ p.1, twist σ p.2)
  twist_refl _ := Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _ := Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)

instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] : HasSigma (∀ i, X i) where
  twist σ x i := twist σ (x i)
  twist_refl _ := funext fun _ => twist_refl _
  twist_trans _ _ _ := funext fun _ => twist_trans _ _ _

instance {m n X : Type} [HasSigma X] : HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m → n → X))

instance : HasSigma ℂˣ where
  twist σ u := Units.map σ.toRingHom.toMonoidHom u
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

instance {n : Type} [Fintype n] [DecidableEq n] : HasSigma (GL n ℂ) where
  twist σ g := GeneralLinearGroup.map σ.toRingHom g
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl

/-- An automorphism fixes K pointwise (under a given embedding). -/
def Fixes (σ : GalC) (K : Type) [Field K] [Algebra K ℂ] : Prop :=
  ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ x

section

variable (K : Type) [Field K] [Algebra K ℂ]
variable {X Y : Type} [HasSigma X] [HasSigma Y]

/-- The point is fixed under all automorphisms over K. -/
def IsRationalPoint (x : X) : Prop :=
  ∀ σ : GalC, Fixes σ K → twist σ x = x

/-- The set is preserved by automorphisms over K. -/
def DefinedOver (s : Set X) : Prop :=
  ∀ σ : GalC, Fixes σ K → MapsTo (twist σ) s s

/-- Equivariance for automorphisms over K. -/
def EquivariantOver (f : X → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ x, twist σ (f x) = f (twist σ x)

/-- Equivariance of function defined on a subset.
Intended for sets defined over K. This does *not* include any condition on regularity. -/
def RationalOn {s : Set X} (f : s → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ (x : X) hx hx', twist σ (f ⟨x, hx⟩) = f ⟨twist σ x, hx'⟩

variable [Preaffine X]

/-- Zariski closure over K: closure including all conjugates. -/
def zClosureOver (s : Set X) : Set X :=
  zClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s)

/-- Coordinates over K. Intended for subsets defined over K. -/
def rcoords (s : Set X) : Subalgebra K (s → ℂ) where
  carrier := {f | f ∈ coords s ∧ RationalOn K f}
  add_mem' {_ _} hf hg :=
    ⟨(coords s).add_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_add σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  mul_mem' {_ _} hf hg :=
    ⟨(coords s).mul_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_mul σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  algebraMap_mem' k := ⟨(coords s).algebraMap_mem (algebraMap K ℂ k),
    fun _ h _ _ _ => h k⟩

end

/-- The coordinates have generators over ℚ. -/
class RationalFrame (X : Type) [Preaffine X] [HasSigma X] : Prop where
  generated (X) : coords X ≤ Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f}

end OAI.NumberTheory.Transcendence.Groups
