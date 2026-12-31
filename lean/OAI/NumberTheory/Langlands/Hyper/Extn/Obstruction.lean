module

public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Computing a connecting class in a larger complex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L A E B : Sys k C}

namespace Extn

variable (e : Extn J A E B) (f : L.Hom B)

def fiber (X : C) : Submodule k (L.obj X × E.obj X) where
  carrier := {x | e.p.app X x.2 = f.app X x.1}
  zero_mem' := by simp
  add_mem' := by rintro ⟨_,_⟩ ⟨_,_⟩; simp; intros; simp_all
  smul_mem' := by rintro _ ⟨_,_⟩; simp; intros; simp_all

def fiberRes {X Y} (u : X ⟶ Y) : e.fiber f Y →ₗ[k] e.fiber f X :=
  ((L.res u).prodMap (E.res u)).restrict (by
    intro x hx
    change e.p.app X (E.res u x.2) = f.app X (L.res u x.1)
    rw [← e.p.natural, ← f.natural, hx])

def fiberIn (X : C) : A.obj X →ₗ[k] e.fiber f X :=
  (LinearMap.prod 0 (e.i.app X)).codRestrict _ (fun _ => (e.zero ..).trans (map_zero _).symm)

/-- Transgression witness: given a local lift over `x`, produce a term whose
differential is `-t(x)`. The ambiguity from changing lift is measured by `u`. -/
structure Comparison {V : Coeff k C} {i : ℤ}
    (u : Cycle (A.single 0) V i) (t : Cycle (L.single 0) V (i+1)) where
  h (X) : e.fiber f X →ₗ[k] V.obj X
  natural {X Y} (v : X ⟶ Y) (x) : V.res v (h Y x) = h X (e.fiberRes f v x)
  homog (X x) : (V.gr X).Homog i (h X x)
  dh (X x) : (V.dg X).d (h X x) = -t.app X x.val.1
  kernel (X x) : h X (e.fiberIn f X x) = u.app X x

namespace Comparison

variable {e f} {V : Coeff k C} {i : ℤ}
  {u : Cycle (A.single 0) V i} {t : Cycle (L.single 0) V (i+1)}

theorem formula [CharZero k] (w : e.Comparison f u t) :
    H.post u (e.boundary f).val = H.cls J t := by
  obtain ⟨R,a,ha⟩ := exists_over f e.resolution
  rw [boundary_val,H.pre_roof ha,H.post_roof,H.cls_eq R t, ← sub_eq_zero, ← map_sub]
  apply Cycle.Null.roof_zero
  let pair (X) : R.obj X →ₗ[k] e.fiber f X :=
    ((R.ε.app X).prod ((LinearMap.snd ..).comp (a.app X))).codRestrict _ (ha X)
  refine ⟨fun X => (w.h X).comp (pair X), ⟨?_,?_⟩,?_⟩
  · intro X Y v x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,w.natural]
    exact congrArg (w.h X) (Subtype.ext (Prod.ext (R.ε.natural v x)
      (let h := congrArg Prod.snd (a.natural v x); h)))
  · intro X r x
    rw [LinearMap.comp_apply, w.homog, add_sub_cancel_right,LinearMap.comp_apply]
    have : pair X ((R.dg X).scale r x) = pair X x := by
      apply Subtype.ext; apply Prod.ext
      · change R.ε.app X _ = R.ε.app X x
        rw [← (R.ε.degree X).eq, L.homog_single, zpow_zero, one_smul]
      · change (a.app X _).2 = (a.app X x).2
        rw [← (a.degree X).eq, cone_scale]
    rw [this]
  · intro X x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,w.dh]
    have : pair X ((R.dg X).d x) = e.fiberIn f X ((a.app X x).1) := by
      apply Subtype.ext; apply Prod.ext
      · exact (R.ε.comm X x).symm
      · change (a.app X _).2 = _
        rw [← a.comm,two.d]; rfl
    rw [this,w.kernel, add_comm (-_), ← sub_eq_add_neg]; rfl

end Comparison
end Extn
end OAI.NumberTheory.Langlands.Hyper
