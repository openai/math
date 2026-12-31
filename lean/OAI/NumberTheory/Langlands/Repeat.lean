module

public import OAI.NumberTheory.Langlands.Reps
public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Repetition of points

Via multiplication by zero on the repetition factor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

variable {C : Ac} [Tensor C] [Rows C]

namespace Row

variable (A : Row C) (I J : Type*) [Finite I] [Nonempty I] [Finite J] [Nonempty J]

def repsMul : Iso ((1 : Row C).reps I * A) (A.reps I) where
  toIsoA :=
    (((1 : Row C).repsIso I).tensor (.refl A.obj)).trans
      (((tRight A.obj).biproIso _).trans
        ((bipro.iso (fun _ ↦ tLUnit A.obj)).trans (A.repsIso I).symm))
  same := by simp [Same]

def repsFlat : Iso ((A.reps J).reps I) (A.reps (I × J)) where
  toIsoA :=
    ((A.reps J).repsIso I).trans
      ((bipro.iso (fun _ ↦ A.repsIso J)).trans
        ((bipro.flattenProd _).trans (A.repsIso _).symm))
  same := .rfl

end Row

namespace LMS

variable {tight : Bool} (S : LMS C tight) {A : Row C} (I : Type*) [Finite I] [Nonempty I]

/-- Repetition of a point. -/
def rep (x : S A) : S (A.reps I) :=
  S.act (A.repsMul I) (S.mul 0 x)

/-- Repetition of a grid on a new index. -/
def tile {J : Type*} [Finite J] [Nonempty J] (x : S (A.reps J)) : S (A.reps (I × J)) :=
  S.act (A.repsFlat I J) (S.rep I x)

end LMS

end

end OAI.NumberTheory.Langlands
