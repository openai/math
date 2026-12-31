module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import Mathlib.Algebra.Module.ULift

/-!
# Morphisms of systems and scalar coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {P Q : Sys k C} {V : Coeff k C} {m : ℤ}

namespace Sys

abbrev Hom (P Q : Sys k C) := Cycle (P.single 0) (Q.single 0) 0

def Hom.mk (f : ∀ X, P.obj X →ₗ[k] Q.obj X)
    (natural : ∀ {X Y} (u : X ⟶ Y) x, Q.res u (f Y x) = f X (P.res u x)) :
    P.Hom Q :=
  Cycle.mk f natural
    (fun X => Grade.degree_zero_iff.mpr fun t x => (map_smul (f X) ((t : k) ^ (0 : ℤ)) x).symm)
    (fun X _ => (map_zero (f X)).symm)

@[simp] lemma Hom.mk_app (f : ∀ X, P.obj X →ₗ[k] Q.obj X) (h) (X) :
    (Hom.mk f h).app X = f X := rfl

def Hom.single (f : P.Hom Q) (i : ℤ) : Cycle (P.single i) (Q.single i) 0 :=
  .mk f.app f.natural
    (fun X => Grade.degree_zero_iff.mpr fun t x => (map_smul (f.app X) ((t:k)^i) x).symm)
    (fun X _ => (map_zero (f.app X)).symm)

end Sys


/-- Constant presheaf (Type 1 input). -/
abbrev Sys.const (k : Type) [Field k] (C : Type 1) [SmallCategory C]
    (M : Type 1) [AddCommGroup M] [Module k M] : Sys k C where
  obj _ := M
  res _ := .id
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- Unit coefficient, i.e. constant scalars. -/
abbrev scalars (k : Type) [Field k] (C : Type 1) [SmallCategory C] :=
  Sys.const k C (ULift k)

namespace Cycle

def ofGlobal (x : ∀ X, V.obj X)
    (nat : ∀ {X Y} (u : X ⟶ Y), V.res u (x Y) = x X)
    (gr : ∀ X, (V.dg X).Homog m (x X)) (cl : ∀ X, (V.dg X).d (x X) = 0) :
    Cycle ((scalars k C).single 0) V m :=
  mk (fun X => (LinearMap.id (R := k)).smulRight (x X) ∘ₗ ULift.moduleEquiv.toLinearMap)
    (by
      intro X Y u a
      change V.res u (a.down • x Y) = _
      rw [map_smul, nat]
      rfl)
    (by
      intro X t a
      change (V.dg X).scale t (a.down • x X) = (t:k)^m •
        (((t:k) ^ (0:ℤ) • a.down) • x X)
      rw [zpow_zero, one_smul, map_smul, gr X t, smul_comm])
    (by
      intro X a
      change (V.dg X).d (a.down • x X) = (0:k) • x X
      rw [map_smul, cl, smul_zero, zero_smul])

variable (f : Cycle ((scalars k C).single 0) V m)

@[simp] lemma ofGlobal_app (x : ∀ X, V.obj X) (nat gr cl) (X) (a) :
    (ofGlobal (m := m) x nat gr cl).app X a = a.down • x X := rfl

lemma app_scalars (X) (a) : f.app X a = a.down • f.app X (ULift.up 1) := by
  rw [← map_smul]
  congr 1
  exact ULift.ext _ _ (mul_one _).symm

lemma scalars_ext {f g : Cycle ((scalars k C).single 0) V m}
    (h : ∀ X, f.app X (ULift.up 1) = g.app X (ULift.up 1)) : f = g := by
  ext X x
  rw [f.app_scalars X x, g.app_scalars X x, h]

end Cycle

end OAI.NumberTheory.Langlands.Hyper
