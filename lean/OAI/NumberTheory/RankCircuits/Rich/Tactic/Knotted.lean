module
public import OAI.NumberTheory.RankCircuits.Rich.Petit
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Attr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

/-- Just the small-kernel condition (without legality). Used for petit
automation. `Congr` can automate even dependent composition across binders. -/
@[rich_pred] def Knotted {I : Obj.{u}} {α : I → Sort v} (x : ∀ i, α i) :=
  OnKernel (fun i j => x i ≍ x j)

variable {I : Obj} {α : I → Sort u} {x : ∀ i, α i}

@[rich_pull] theorem Knotted.pull {J : Obj} (h : Knotted x)
    (f : J → I) (hf : IsInternal f) :
    Knotted (fun j => x (f j)) := OnKernel.pull h hf

@[rich high] theorem Knotted.const {A : Sort u} (x : A) :
    Knotted (fun _ : I => x) := OnKernel.all fun _ _ => .refl _

@[rich 300] theorem Knotted.domain [Testable I] : Knotted x :=
  (OnKernel.test (f := fun i : I => i) (by is_internal)).mp (by rintro i _ rfl; rfl)

namespace RichMeta.Knot

theorem plug {R Q : I → I → Prop} (h : OnKernel fun i j => R i j → Q i j)
    (a : OnKernel R) : OnKernel Q :=
  (h.and a).mp fun _ _ hh => hh.1 hh.2

theorem proof {p q : Prop} (a : p) (b : q) : a ≍ b :=
  proof_irrel_heq ..

theorem cod (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    C ≍ D := by
  obtain rfl := eq_of_heq h
  exact heq_of_eq (funext fun _ => eq_of_heq (H _ _ (.refl _)))

theorem piEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    (∀ x, C x) ≍ (∀ y, D y) := by
  have e := cod _ _ _ _ h H
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq e
  rfl

theorem applyEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y) (a : A) (b : B)
    (fg : f ≍ g) (ab : a ≍ b) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    f a ≍ g b := by
  cases ab
  obtain rfl := eq_of_heq (cod _ _ _ _ (.refl _) H)
  obtain rfl := eq_of_heq fg
  rfl

theorem lambdaEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y)
    (h : A ≍ B) (fg : ∀ x y, x ≍ y → f x ≍ g y) :
    f ≍ g := by
  exact Function.hfunext (eq_of_heq h) fg

/-- Internal knot search goal in an open binder context; see Congr. -/
def Open (R : I → I → Prop) : Prop := OnKernel R
