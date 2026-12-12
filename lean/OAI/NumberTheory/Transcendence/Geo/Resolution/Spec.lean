module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Resolution of singularities: interface

For smooth `U` immersed (e.g., open) in quasi-projective `X` over a field
of characteristic zero, we can construct a projective morphism `Y → X`
restricting to an isomorphism over `U`, with `Y` smooth and the complement
of `U` a **strict** normal crossings boundary. We can also accommodate an
existing SNC divisor on `U`.

Variants include SNC projective compactification of smooth affine `U`
with boundary supporting an ample divisor (here stated by requiring the
boundary be the set-theoretic intersection with a hyperplane).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Resolution

variable {U X : Scheme.{0}} {k : Type} [Field k]

/-- A smooth quasi-projective model with strict normal crossings boundary. -/
structure Model (u : U ⟶ Sp k) where
  Y : Scheme.{0}
  π : Y ⟶ Sp k
  [quasiProjective : IsQuasiProjective π]
  j : U ⟶ Y
  [openImm : IsOpenImmersion j]
  over : j ≫ π = u
  dense : DenseRange j
  n : ℕ
  V : Fin n → Y.IdealSheafData
  snc : π.SNC V
  irreducible (i : Fin n) : IsIrreducible ((V i).support : Set Y)
  range (y : Y) : y ∈ Set.range j ↔ ∀ i, y ∉ (V i).support

attribute [instance] Model.quasiProjective Model.openImm

namespace Model

variable {u : U ⟶ Sp k} (M : Model u)

instance : Smooth M.π := M.snc.smooth

/-- A projective map to `X` is an isomorphism over `U` via the specified map `M.j`. -/
structure Resolves (g : U ⟶ X) (f : X ⟶ Sp k) (p : M.Y ⟶ X) : Prop where
  projective : IsProjective p
  projective_comp : IsProjective f → IsProjective M.π
  over : p ≫ f = M.π
  comm : M.j ≫ p = g
  preimage : p ⁻¹' Set.range g = Set.range M.j
  isPullback : IsPullback M.j (𝟙 U) p g

/-- Existing boundary components can be extended so that horizontal
and vertical divisors together have strict normal crossings. -/
def Extends {ι : Type} (D : ι → U.IdealSheafData) : Prop :=
  ∃ H : ι → M.Y.IdealSheafData,
    (∀ i, (H i).comap M.j = D i) ∧ M.π.SNC (Sum.elim H M.V)

/-- The boundary is set-theoretically a hyperplane section for some embedding. -/
def Hyperplane : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : M.Y ⟶ PSpace ι) (i : ι),
    IsClosedImmersion (Limits.prod.lift M.π g) ∧
    ∀ y : M.Y, g y ∈ PSpace.chart i ↔ y ∈ Set.range M.j

end Model

end Resolution

open Resolution

/-- Assembly interface for resolution and SNC compactification. -/
class Resolution : Prop where
  resolve {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    (h : Smooth (g ≫ f)) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p
  compactify {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π
  compactifyAffine {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane
  resolveExt {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    {ι : Type} (D : ι → U.IdealSheafData) (h : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D
  compactifyExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D
  compactifyAffineExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D

end OAI.NumberTheory.Transcendence
