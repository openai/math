module

public import OAI.NumberTheory.Langlands.LMS.Section

/-!
# Recentering and rescaling (API)
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} {S : LMS C t}

/-- Recentering at a section and rescaling lengths. -/
structure Resize (p : S.Section) (c : ℝ) (T : LMS C t) where
  toFun {A} : S A → T A
  pos : 0 < c
  bijective (A) : Function.Bijective (@toFun A)
  dist_eq {A} (x y : S A) : dist (toFun x) (toFun y) = c * dist x y
  le_iff {A} (x y : S A) : toFun x ≤ toFun y ↔ x ≤ y
  rk_eq {A} (x : S A) : rk (toFun x) = c * (rk x - rk (p A))
  map_center (A) : toFun (p A) = 0
  map_shift {A} (x : S A) (s : ℝ) : toFun (shift x s) = shift (toFun x) (c * s)
  map_act {A B} (e : Row.Iso A B) (x : S A) : toFun (S.act e x) = T.act e (toFun x)
  map_sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    toFun (S.sum h x y) = T.sum h (toFun x) (toFun y)
  map_mul {A B} (x : S A) (y : S B) : toFun (S.mul x y) = T.mul (toFun x) (toFun y)

namespace Resize
variable {p : S.Section} {c : ℝ} {T : LMS C t} {A : Row C}

instance : CoeFun (Resize p c T) (fun _ => ∀ {A}, S A → T A) := ⟨toFun⟩

variable (f : Resize p c T)

theorem injective : Function.Injective (f.toFun : S A → T A) := (f.bijective A).1
theorem surjective : Function.Surjective (f.toFun : S A → T A) := (f.bijective A).2

noncomputable def orderIso (A : Row C) : S A ≃o T A where
  toEquiv := Equiv.ofBijective f.toFun (f.bijective A)
  map_rel_iff' := fun {x y} => f.le_iff x y

@[simp] theorem orderIso_apply (x : S A) : f.orderIso A x = f x := rfl

theorem map_sup (x y : S A) : f (x ⊔ y) = f x ⊔ f y := (f.orderIso A).map_sup x y

theorem map_inf (x y : S A) : f (x ⊓ y) = f x ⊓ f y := (f.orderIso A).map_inf x y

noncomputable def inv (y : T A) : S A := (f.orderIso A).symm y

@[simp] theorem apply_inv (y : T A) : f (f.inv y) = y := (f.orderIso A).apply_symm_apply y
@[simp] theorem inv_apply (x : S A) : f.inv (f x) = x := (f.orderIso A).symm_apply_apply x

theorem dist_zero (x : S A) : dist (f x) 0 = c * dist x (p A) := by
  rw [← f.map_center, f.dist_eq]

end Resize

/-- Existence of resize. `Resize.cone` if p = 0 will be a direct lemma. -/
class ResizeTheory : Prop where
  exists_resize {C : Ac.{u}} [Tensor C] [Rows C] {t : Bool} {S : LMS C t}
    (p : S.Section) (c : ℝ) (hc : 0 < c) : ∃ T, Nonempty (Resize p c T)

end OAI.NumberTheory.Langlands.LMS
