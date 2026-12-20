module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CrystallineExtension


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

open CategoryTheory AlgebraicGeometry

universe u v w

section Eval

variable {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)]
variable (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]

lemma isBC_eval (i : ι) : IsBC (Pi.evalRingHom R i) (fun x : ∀ j, M j => x i) := by
  classical
  let e : (∀ j, M j) →ₛₗ[Pi.evalRingHom R i] M i := ⟨⟨(· i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine IsBC.of_lift_unique e ?_
  intro P _ _ f
  have hf (x : ∀ j, M j) (a : R i) :
      f (Pi.single i (a • x i)) = a • f x := by
    rw [show Pi.single (M := M) i (a • x i) = Pi.single (M := R) i a • x from ?_,
      map_smulₛₗ]
    · simp
    · ext j; by_cases h : j = i
      · subst j; simp
      · simp [h]
  let g : M i →ₗ[R i] P :=
    { toFun := fun x => f (Pi.single i x)
      map_add' := by intros; rw [Pi.single_add, map_add]
      map_smul' := fun a x => by simpa using hf (Pi.single i x) a }
  refine ⟨g, fun x => ?_, fun h hh => ?_⟩
  · change f (Pi.single i (x i)) = f x
    simpa using hf x 1
  · ext x
    have hx := hh (Pi.single i x)
    change h (Pi.single i x i) = f (Pi.single i x) at hx
    change h x = f (Pi.single i x)
    simpa using hx

end Eval

variable {k : Type} [CommRing k]

section Pi

variable {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)]
variable (H : ∀ i, Coh.{u} k (R i))

@[implicit_reducible] def pi : Coh k (∀ i, R i) where
  g X n := ∀ i, (H i).g X n
  one X i := (H i).one X
  cup X _ _ _ h :=
    { toFun := fun x =>
        { toFun := fun y i => (H i).cup X h (x i) (y i)
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  one_cup X _ x := funext fun i => (H i).one_cup X (x i)
  assoc X _ _ _ _ _ _ h h' e x y z :=
    funext fun i => (H i).assoc X h h' e (x i) (y i) (z i)
  comm X _ _ _ h x y := funext fun i => (H i).comm X h (x i) (y i)
  pull f n :=
    { toFun := fun x i => (H i).pull f n (x i)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

def piEval (i : ι) (good : SchFT k → Prop) :
    (pi H).Ext (H i) (Pi.evalRingHom R i) good where
  map _ n := (isBC_eval (fun j => (H j).g _ n) i).linearMap
  one _ := rfl
  pull _ _ _ _ _ := rfl
  cup _ _ _ _ _ _ _ := rfl
  isBC _ n := isBC_eval (fun j => (H j).g _ n) i

@[simp] lemma piEval_apply (i : ι) (good : SchFT k → Prop) {X} (hx : good X) (n : ℤ)
    (x : (pi H).g X n) :
    (piEval H i good).map hx n x = x i := rfl

end Pi

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
