module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PairModels

/-!
# The Hodge filtration by relative logarithmic forms

The degree filtration of the relative logarithmic complex models the filtration
on relative de Rham cohomology. We record split injectivity, compatibility with
regular base change, and the description in a chosen frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms

open AlgebraicGeometry CategoryTheory
open Geo OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Marked OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts LogRecipe MarkedSpread

variable {A B n : Type} [CommRing A] [CommRing B] {i : ℤ}

section

variable (X : Cell (SNC A)) (t : A →+* B) (p : ℤ)

/-- Cohomology of the degree filtration piece. -/
abbrev FH (i : ℤ) := (X.coh (LogF A p)).H i

/-- Inclusion-induced map. -/
def inc (i : ℤ) : FH X p i →ₗ[A] LH X i :=
  (X.cohNat (Loginc A p)).HLinear (Cell.cohNat_linear (Loginc_linear _)) i

/-- Pullback on the filtration piece. -/
abbrev filteredBase :
    X.coh (LogF A p) ⟶ₖ (outer X t).coh (LogF B p) :=
  X.cohAlong (SnPair.baseChangeFunctor (Sp.map t))
    (logsBase (DiffSpace.derivedF p) t)

end

/-- Layers on an affine. -/
structure Layers (X : Cell (SNC A)) : Prop where
  regular : IsRegularRing A
  uniform : Uniform X
  split (p i : ℤ) :
    ∃ g : LH X i →ₗ[A] FH X p i, g ∘ₗ inc X p i = LinearMap.id
  bc {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (p i : ℤ) :
    IsBC t ((filteredBase X t p).H i)
  square {B : Type} [CommRing B] (t : A →+* B) (p i : ℤ) (x : FH X p i) :
    (base X t).H i (inc X p i x) =
      inc (outer X t) p i ((filteredBase X t p).H i x)

/-- Range of matrix in this frame accurately describes Fᵖ. -/
def RealizesFiltration [Fintype n] (X : Cell (SNC A)) (b : Module.Basis n A (LH X i))
    (p : ℤ) (M : Matrix n n A) : Prop :=
  LinearMap.range (b.equivFun.toLinearMap ∘ₗ inc X p i) =
    LinearMap.range M.mulVecLin

structure FilteredComparison : Prop where
  layers (W : MarkedSpread) (X : Cell (SNC W.A)) :
    Uniform X → Layers X
  /-- Read F using a spread frame,
  any realization by relative log forms as in the witness,
  any projector correct at the distinguished generic point. -/
  reads {W : MarkedSpread} {Z : Cell (SchFT W.A)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n]
    (m : SpreadFrame W Z i n)
    (X : Cell (SNC W.A)) (u : Uniform X) (f : inside X ⟶ Z)
    (b : Module.Basis n W.A (LH X i))
    (shows : m.frame.Shows f (fun j => restrictClass X (b j)))
    (p : ℤ) (M : Matrix n n W.A) (idem : IsIdempotentElem M)
    (x : Fiber Z (W.pointAt W.origin).toRingHom)
    (correct :
      ((m.atFiber (.id ℂ) x W.origin rfl).arch ⊤).FdR id p =
      LinearMap.range (M.map (W.pointAt W.origin)).mulVecLin) :
    RealizesFiltration X b p M

  /-- Properties above persist. -/
  persists {A B : Type} [CommRing A] [CommRing B] [IsRegularRing B]
    (X : Cell (SNC A)) (h : Layers X) (t : A →+* B) :
    Layers (outer X t) ∧
      ∀ {n : Type} [Fintype n] {i : ℤ}
        (b : Module.Basis n A (LH X i)) (p : ℤ) (M : Matrix n n A),
        RealizesFiltration X b p M →
          RealizesFiltration (outer X t) ((h.uniform.bc t i).basis b) p (M.map t)

end OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms
