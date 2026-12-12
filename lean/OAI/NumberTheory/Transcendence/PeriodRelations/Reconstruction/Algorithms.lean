module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Representation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Logic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Sparse
public import OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Coefficients

/-!
# Internal reconstruction API

Assembly nodes for PT algorithms for use elsewhere:

* **Early**: shrink to the identity component by a field extension;
  also get a basis of the fixed space under Π, or under M.
  Achieved without recovering the comparison torsor.
* **API**:
  - ConstructibleMaps.View of torsors, groups.
  - Component field.
  - Relations RGB for entries of P and its inverse.
* **Action**: Hodge vectors with Galois action on them.

The algorithms are uniform for inputs in the sense of Marked.Basic
(also an index encoding via StaticFin where appropriate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open Polytime Marked Matrix Groups MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- An integral basis of the fixed lattice, spanning also over ℂ. -/
structure FixedBasis (G : Subgroup (GL n ℂ)) {d : ℕ}
    (v : Fin d → n → ℤ) : Prop where
  independent : LinearIndependent ℂ (fun i j => (v i j : ℂ))
  span (x) : (∀ g ∈ G, g.val *ᵥ x = x) ↔
    x ∈ Submodule.span ℂ (Set.range (fun i j => (v i j : ℂ)))
  integral (x : n → ℤ) :
    (let y := fun j => (x j : ℂ); ∀ g ∈ G, g.val *ᵥ y = y) ↔
      x ∈ Submodule.span ℤ (Set.range v)

/-- Compute such a basis. -/
def getFixedBasis [PRep n] (G : Subgroup (GL n ℂ)) :=
  SOMEP (d : ℕ) (v : Fin d → n → ℤ), Ensure (FixedBasis G v) (Static d ∧ₚ Get v)

def Shrunk (Y : Sys K n) (E : IntermediateField ℚ ℂ) : Prop :=
  NumberField E ∧ K ≤ E ∧ Y.componentField ≤ E ∧
    ∀ h : K ≤ E, (Y.base h).group = Y.mt RI.hod

/-- Achieved before torsor reconstruction. -/
class Early : Prop where
  shrink : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ FINDP E, Shrunk Y E)
  arithmetic : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ getFixedBasis Y.group)
  geometric : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ getFixedBasis (Y.mt RI.hod))

/-- Torsors, groups, and period relations. -/
class API : Prop where
  geometric : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (zClosureOver qbar {Y.P}))
  arithmetic : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (zClosureOver K {Y.P}))
  mt : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (SetLike.coe (Y.mt RI.hod)))
  group : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (SetLike.coe Y.group))
  componentField : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ
      Ensure (NumberField Y.componentField ∧ K ≤ Y.componentField) (Get Y.componentField))
  components : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ
        INPUTP χ : qbar, ALLP _ : External.primitive Y.componentField χ,
        SOMEP (d : ℕ) (key : Fin d → qbar) (component : Fin d → Set (GL n ℂ)),
        Ensure
          (Function.Injective key ∧
           ∃ rows, LabelTable Y χ rows ∧
             Set.range (fun i => (key i, component i)) = rows)
          (Static d ∧ₚ Get key ∧ₚ ConstructibleMaps.View component))
  splitting : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
        SOMEP w b q, Ensure (HodgeSplit Y w b q)
          (Static w ∧ₚ Get b.val ∧ₚ Get q.val))
  relations : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
        ALLP m : Groebner.MonOrd (Bool × n × n), StaticHigh m ⟶ₚ
        let G := Groebner.rgb m (Groebner.rel qbar (glEntries Y.P))
        Ensure (∀ p ∈ G, Semialgebraic.CoeffsIn Y.componentField p)
          (Get G ∧ₚ Static G.card ∧ₚ Static (G.sup MvPolynomial.totalDegree)))

/-- Galois action on the Hodge vectors, on a basis. We compute the images of
the basis vectors themselves in ambient coordinates. -/
structure HodgeAction (Y : Sys K n) {d : ℕ}
    (v : Fin d → n → ℤ) (act : GK K → Fin d → n → ℤ) : Prop where
  fixed : FixedBasis (Y.mt RI.hod) v
  hodge : HodgeVectorBasis Y (fun i j => v i j)
  rho (ℓ σ i) :
    (Y.rho ℓ σ).val *ᵥ (fun j => (v i j : ℂ)) = fun j => (act σ i j : ℂ)

class Action : Prop where
  vectors : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
        SOMEP (d : ℕ) (v : Fin d → n → ℤ) (act : GK K → Fin d → n → ℤ),
        Ensure (HodgeAction Y v act) (Static d ∧ₚ Get v ∧ₚ AlgebraicNumbers.galRep K act))

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
