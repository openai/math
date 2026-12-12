module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
public import OAI.NumberTheory.Transcendence.Shared.Logs

/-!
# Kummer specifications

We use exact sequences in the concrete system category; exactness checked on
Betti realization as complex vector spaces. This lets us state precisely the
classification of **all** extensions, in terms of actual effective logarithms.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open scoped TensorProduct

/-- Map scalar in ℂ to its additive class in k× ⊗ ℚ, on logarithms. -/
def kummerClass : logSpace →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (↥qbar)ˣ) :=
  let f : logSpace →+ (ℚ ⊗[ℤ] Additive (↥qbar)ˣ) :=
    ((TensorProduct.mk ℤ ℚ (Additive (↥qbar)ˣ) 1).toAddMonoidHom.comp
      { toFun z :=
          Additive.ofMul (Units.mk0 ⟨Complex.exp z, z.2⟩
            (fun h => Complex.exp_ne_zero _ (congr_arg (Subtype.val (p := fun x => x ∈ qbar)) h)))
        map_zero' := by
          apply Additive.toMul.injective
          apply Units.ext
          apply Subtype.ext
          exact Complex.exp_zero
        map_add' := by
          intro z w
          apply Additive.toMul.injective
          apply Units.ext
          apply Subtype.ext
          exact Complex.exp_add _ _ })
  { f with map_smul' := map_rat_smul f }

/-- Short exact sequence with Tate sub, unit quotient. -/
structure KummerExtension (X : HSys n)
    (i : Matrix n Unit ℂ) (p : Matrix Unit n ℂ) : Prop where
  sub : hTate.IsHom X i
  monic : Function.Injective i.mulVec
  proj : X.IsHom (RSys.unit qbar HT) p
  epic : Function.Surjective p.mulVec
  exact_mid : LinearMap.range i.mulVecLin = LinearMap.ker p.mulVecLin

/-- Inclusion of Tate (first coordinate). -/
def kummerIn : Matrix (Fin 2) Unit ℂ := of fun i _ => ![1,0] i

/-- Projection to unit (second coordinate). -/
def kummerOut : Matrix Unit (Fin 2) ℂ := of fun _ j => ![0,1] j

/-- Isomorphism of short exact sequences to standard form. -/
def IsKummer (X : HSys n) (i : Matrix n Unit ℂ) (p : Matrix Unit n ℂ) (z : ℂ) : Prop :=
  ∃ f : Matrix (Fin 2) n ℂ, X.IsHom (kummer z) f ∧ Function.Bijective f.mulVec ∧
    f * i = kummerIn ∧ kummerOut * f = p

/-- Matrix from the usual pullback over the unit (two Tate coordinates followed by
the common quotient coordinate) to an extension, over the identity on the unit,
sending the two Tate copies by a pair of scalars. With (1,0), (0,1) these are
the two pullback projections. -/
def baerMap (r s : ℚ) : Matrix (Fin 2) (Fin 3) ℂ := !![r,s,0; 0,0,1]

/-- Kummer classification in system categories used for forming the common
Kummer quotient. Predicates here are to be tensor-closed, including subquotients.

The `baer` clause witnesses compatibility with Baer addition and scalar multiplication:
indeed the (1,0) and (0,1) maps in this clause are a pullback diagram over the unit
(as is immediate on Betti realizations); the general (r,s) map is a pushout along (r,s)
of the Tate pair (again clear on Betti). The clause uses canonical coordinates, even
specifying the splitting behaviour.

All extension classes in T are exhausted. For the first-side predicate A we only need
that Kummer systems occur there identically.
-/
structure KummerResult (A T : RSys.Pred qbar HT) : Prop where
  surjective : Function.Surjective kummerClass
  class_eq (z w : logSpace) : kummerClass z = kummerClass w ↔
    (z : ℂ) - (w : ℂ) ∈ Submodule.span ℚ {tatePeriod}
  iso_iff (z w : logSpace) :
    IsKummer (kummer z) kummerIn kummerOut w ↔ kummerClass z = kummerClass w
  standard (z) : KummerExtension (kummer z) kummerIn kummerOut
  baer (z w : ℂ) :
    ∃ Y : HSys (Fin 3), Y.Subquotient ((kummer z).sum (kummer w)) ∧
      ∀ r s : ℚ, Y.IsHom (kummer (r • z + s • w)) (baerMap r s)
  in_A (z : logSpace) : A (kummer z)
  in_T (z) : T (kummer z) ↔ z ∈ logSpace
  classified {i : Type} [DecidableEq i] [Fintype i] {X : HSys i} {a b} :
    T X → KummerExtension X a b → ∃ z : logSpace, IsKummer X a b z

end OAI.NumberTheory.Transcendence.MixedTate
