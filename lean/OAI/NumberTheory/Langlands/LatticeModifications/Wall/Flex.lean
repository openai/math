module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

/-!
# Perturbing the inputs to a model

We take account of the level in the parameter through which a
construction is made. A model allowing perturbations at precision
`N` needs lifts of changes of frame when inputs have errors divisible
by that power of the parameter. This is tested by maps with an extra
free parameter (per panel), the error divided by the specified power,
rather than pointwise, so there is no need to keep track of continuity
losses between models or between fields of scalars.

We just require existence of lifts specializing correctly, not
an action law in the extra parameter.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster} {S : Shape R}
variable {A B : R.Alg}

/-- Precision of perturbation (`none` means exact). -/
abbrev Precision (S : Shape R) := S.Panel → Option ℕ+

namespace Precision

def exactOnly (S : Shape R) : Precision S := fun _ => none

def power {C : Type} [Semiring C] (t : C) : Option ℕ+ → C
  | none => 0
  | some n => t ^ (n:ℕ)

end Precision

namespace Trait

variable (T : Trait S) (N : Precision S)

def offset {C : Type} [CommRing C] [Algebra R.k C] (t : C) (e : S.Panel → C) :
    S.Panel → C :=
  fun i => T.eval t i + Precision.power t (N i) * e i

def adjust (t : R.Coord A) (e : S.inputs A) : S.inputs A :=
  T.offset N t e


lemma map_adjust (f : A ⟶ B) (t : R.Coord A) (e : S.inputs A) :
    S.inputs.map f (T.adjust N t e) =
    T.adjust N (R.line.map f t) (S.inputs.map f e) := by
  let g := (core.map R.p f).hom
  funext i
  change g (T.eval t i + Precision.power t (N i) * e i) =
    T.eval (g t) i + Precision.power (g t) (N i) * g (e i)
  rw [map_add, map_mul, T.map_eval]
  cases N i <;> simp [Precision.power]

@[simp] lemma adjust_at_zero (e : S.inputs A) :
    T.adjust N (0 : R.Coord A) e = 0 := by
  funext i
  change T.eval 0 i + Precision.power _ _ * _ = (0 : R.Coord A)
  cases N i <;> simp [Precision.power]

lemma allowed_adjust (t : R.Coord A) (e : S.inputs A) :
    Allowed t (T.adjust N t e) :=
  fun f h => by rw [map_adjust, h, adjust_at_zero]

@[simp] lemma adjust_zero (t : R.Coord A) :
    T.adjust N t 0 = T.input.app t := by
  funext i
  change T.eval t i + _ * 0 = _
  rw [mul_zero, add_zero]
  rfl

lemma adjust_exactOnly (t : R.Coord A) (e : S.inputs A) :
    T.adjust (.exactOnly S) t e = T.input.app t := by
  funext i
  change T.eval t i + 0 * _ = _
  rw [zero_mul, add_zero]
  rfl

end Trait


namespace Model

variable {O : Layer S} {T : Trait S} (M : Model O T)

def flexBase : M.space ⟶ R.line := M.map ≫ O.t

lemma input_eq (x : M.space A) : M.input.app x = T.input.app (M.flexBase.app x) :=
  (M.equivariant.inputs x).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- A choice of lifts for perturbations. -/
structure FlexLift (N : Precision S) where
  lift {A : _} (x : M.space A) (e : S.inputs A) (a : S.Actor O.level A)
    (h : a.Fits (T.adjust N (M.flexBase.app x) e)) : M.space A
  over {A : _} (x : M.space A) e a h :
    M.map.app (lift x e a h) =
      O.lift _ a (M.map.app x) h (T.allowed_adjust _ _ _)
  natural {A B : _} (f : A ⟶ B) x e a h :
    M.space.map f (lift x e a h) =
      lift (M.space.map f x) (S.inputs.map f e) (Actor.map f a)
        (by rw [M.flexBase.naturality, ← T.map_adjust]; exact h.map f)
  special {A : _} (x : M.space A) e a h (hx : M.flexBase.app x = (0 : R.Coord A)) :
    lift x e a h = M.act.act a x (by
      rw [M.input_eq, hx, T.input_zero]
      rwa [hx, T.adjust_at_zero] at h)

/-- Reframing lifts through a universal polynomial perturbation. -/
def Flex (N : Precision S) : Prop := Nonempty (M.FlexLift N)


set_option backward.isDefEq.respectTransparency.types false in
lemma flex_exact : M.Flex (.exactOnly S) :=
  ⟨{
    lift x _ a h := M.act.act a x (by rwa [M.input_eq, ← T.adjust_exactOnly])
    over x e a h := (M.equivariant.act ..).trans (O.lift_congr
      (T.adjust_exactOnly _ e).symm rfl rfl)
    natural _ _ _ _ _ := M.act.map_act ..
    special _ _ _ _ _ := rfl
  }⟩

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
