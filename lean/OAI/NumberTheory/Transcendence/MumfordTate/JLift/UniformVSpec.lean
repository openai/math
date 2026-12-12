module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

open Polynomial

section

variable {A B : Type} [CommRing A] [CommRing B]

def nodeEqn (a : A) : A[X][X] :=
  C X * X - C (C a)

/-- `A[x,y] / (xy-a)`. We present it by adjoining a root to `A[x]`. -/
def Node (a : A) := AdjoinRoot (nodeEqn a)

namespace Node

variable (a : A)

instance : CommRing (Node a) :=
  inferInstanceAs (CommRing (AdjoinRoot _))

/-- Projection to the `x` line. -/
def proj : A[X] →+* Node a := AdjoinRoot.of _

/-- Structural morphism. -/
def inc : A →+* Node a := (proj a).comp C

def x : Node a := proj a X

def y : Node a := AdjoinRoot.root _

@[simp] theorem proj_X : proj a X = x a := rfl

@[simp] theorem proj_C (b) : proj a (C b) = inc a b := rfl

theorem xy : x a * y a = inc a a := by
  have : eval₂ (proj a) (y a) (nodeEqn a) = 0 := AdjoinRoot.eval₂_root _
  simpa [nodeEqn, sub_eq_zero] using this

variable (f : A →+* B) (s t : B) (h : s * t = f a)

def eval (h : s * t = f a) : Node a →+* B :=
  AdjoinRoot.lift (eval₂RingHom f s) t (by simp [nodeEqn, h])

theorem eval_proj (p) : eval a f s t h (proj a p) = eval₂ f s p :=
  AdjoinRoot.lift_of ..

@[simp] theorem eval_x : eval a f s t h (x a) = s := by rw [x, eval_proj, eval₂_X]

@[simp] theorem eval_inc (b) : eval a f s t h (inc a b) = f b := by
  rw [← proj_C, eval_proj, eval₂_C]

@[simp] theorem eval_y : eval a f s t h (y a) = t := AdjoinRoot.lift_root ..

theorem hom_ext {a : A} {f g : Node a →+* B} (hx : f (x a) = g (x a)) (hy : f (y a) = g (y a))
    (hc : ∀ b, f (inc a b) = g (inc a b)) : f = g := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  exact Polynomial.ringHom_ext hc hx

theorem _root_.OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V.affineLine_fp :
    (C (R := A)).FinitePresentation := by
  change (algebraMap A A[X]).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

theorem proj_fp : (proj a).FinitePresentation := by
  change (algebraMap A[X] (AdjoinRoot _)).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

theorem inc_fp : (inc a).FinitePresentation :=
  (proj_fp a).comp affineLine_fp

end Node

end

variable {R : Type} [CommRing R]

/-- A class of "nice" charts, not necessarily smooth, built from affine lines, étale
morphisms and nodes (`xy=a`). -/
inductive Nice : {Z : Scheme.{0}} → (Z ⟶ Sp R) → Prop where
  | base : Nice (𝟙 (Sp R))
  | etale {Y Z : Scheme} [IsAffine Y] (f : Y ⟶ Z) [Etale f]
      {π : Z ⟶ Sp R} (h : Nice π) : Nice (f ≫ π)
  | line {A : Type} [CommRing A] {π : Sp A ⟶ Sp R}
      (h : Nice π) : Nice (Sp.map C ≫ π)
  | node {A : Type} [CommRing A] (a : A) {π : Sp A ⟶ Sp R}
      (h : Nice π) : Nice (Sp.map (Node.inc a) ≫ π)

namespace Nice

variable {Z : Scheme} {π : Z ⟶ Sp R}

theorem affine (h : Nice π) : IsAffine Z := by
  cases h <;> infer_instance

theorem lfp (h : Nice π) : LocallyOfFinitePresentation π := by
  induction h with
  | base => infer_instance
  | etale => infer_instance
  | @line A =>
    have : LocallyOfFinitePresentation (Sp.map (C (R := A))) :=
      (LocallyOfFinitePresentation.SpecMap_iff _).mpr affineLine_fp
    infer_instance
  | node a _ _ =>
    have : LocallyOfFinitePresentation (Sp.map (Node.inc a)) :=
      (LocallyOfFinitePresentation.SpecMap_iff _).mpr (Node.inc_fp a)
    infer_instance

end Nice

/-- Locally on its source, `f` factors through a nice chart. -/
def ViaNice {X Y : Scheme} (π : X ⟶ Sp R) (f : Y ⟶ X) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ IsAffineOpen U ∧
    ∃ (Z : Scheme) (g : U.toScheme ⟶ Z) (q : Z ⟶ X),
      g ≫ q = U.ι ≫ f ∧ Nice (q ≫ π)

/-- Local uniformization statement over the valuation ring of an algebraically closed
valued field of characteristic zero. There is no hypothesis on residue characteristic
or valuation rank.

We only ask to cover the generic fibre by a proper map, accounting for vertical pieces
in the input scheme. -/
class LocalUniformization : Prop where
  uniformize {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {O : ValuationSubring K} {X : Scheme} [IsAffine X]
    (π : X ⟶ Sp O) [LocallyOfFinitePresentation π] :
    ∃ (Y : Scheme) (f : Y ⟶ X),
      IsProper f ∧ LocallyOfFinitePresentation f ∧
      (∀ x : X, (π x).asIdeal = ⊥ → x ∈ Set.range f) ∧ ViaNice π f

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
