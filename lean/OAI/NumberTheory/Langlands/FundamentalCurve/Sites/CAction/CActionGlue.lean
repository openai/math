module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-!
# Sheafification with continuous action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

namespace CAction

variable {F G H : D.Testᵒᵖ ⥤ ModuleCat.{1} R} {A : CAction F} {B : CAction G} {C : CAction H}

theorem Compat.id (A : CAction F) : A.Compat A (𝟙 F) := fun _ _ _ => rfl

theorem Compat.comp {t : F ⟶ G} {s : G ⟶ H} (ht : A.Compat B t) (hs : B.Compat C s) :
    A.Compat C (t ≫ s) := fun X c x => by
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [ht, hs]

theorem Compat.app {t : F ⟶ G} (ht : A.Compat B t) (X) (c) (x : VAt F X) :
    appm t X (A.act X c x) = B.act X c (appm t X x) := ht X c x

variable (A)

theorem resm_act (f : Y ⟶ X) (c) (x : VAt F X) :
    resm F f (A.act X c x) = A.act Y (c.comp (locMap f)) (resm F f x) :=
  A.natural _ _ _

local notation "F'" => sheafify D.J F

namespace Glue

theorem exists_act (c : C(X.base.space, R)) (x : VAt F' X) :
    ∃ z : VAt F' X, ∀ ⦃Y⦄ (f : Y ⟶ X) (y : VAt F Y), ηm F Y y = resm F' f x →
      resm F' f z = ηm F Y (A.act Y (c.comp (locMap f)) y) := by
  have hs := isSheaf_module_iff.mp (sheafy_module F)
  let P : ∀ ⦃Y⦄, (Y ⟶ X) → VAt F' Y → Prop := fun Y f z =>
    ∃ y, ηm F Y y = resm F' f x ∧ z = ηm F Y (A.act Y (c.comp (locMap f)) y)
  refine (existsUnique_glue hs P ?_ ?_ ?_).exists.imp fun z hz _ f y e => hz f _ ⟨y,e,rfl⟩
  · apply (locally_ηm x).mono
    rintro Y f ⟨y,e⟩
    exact ⟨_, y, e, rfl⟩
  · rintro Y f _ ⟨y,e,rfl⟩ Z g
    refine ⟨resm F g y, by rw [← resm_ηm, e, resm_comp_apply], ?_⟩
    change resm F' g _ = _
    rw [resm_ηm, resm_act, locMap_comp]
    rfl
  · rintro Y f _ _ ⟨y,e,rfl⟩ ⟨w,d,rfl⟩
    apply ηm_eq_iff.mpr
    exact (ηm_eq_iff.mp (e.trans d.symm)).mono fun _ _ h => by rw [resm_act,resm_act,h]

def op (c : C(X.base.space, R)) (x : VAt F' X) : VAt F' X :=
  (exists_act A c x).choose

theorem eqn (c : C(X.base.space, R)) {x : VAt F' X}
    {f : Y ⟶ X} {y : VAt F Y} (h : ηm F Y y = resm F' f x) :
    resm F' f (op A c x) = ηm F Y (A.act Y (c.comp (locMap f)) y) :=
  (exists_act A c x).choose_spec f y h

def lin (c : C(X.base.space, R)) : Module.End R (VAt F' X) where
  toFun := op A c
  map_add' x w := by
    apply Locally.eqm (sheafy_module F)
    apply ((locally_ηm x).and (locally_ηm w)).mono
    rintro Y f ⟨⟨y,e⟩, ⟨z,d⟩⟩
    have h : ηm F Y (y+z) = resm F' f (x+w) := by rw [map_add,map_add,e,d]
    rw [eqn A c h, map_add (resm _ _), eqn A c e, eqn A c d, map_add, map_add]
  map_smul' r x := by
    rw [RingHom.id_apply]
    apply Locally.eqm (sheafy_module F)
    apply (locally_ηm x).mono
    rintro Y f ⟨y,e⟩
    have h : ηm F Y (r • y) = resm F' f (r • x) := by rw [map_smul,map_smul,e]
    rw [eqn A c h, map_smul (resm _ _), eqn A c e, map_smul, map_smul]

theorem const (r : R) :
    lin (X := X) A (.const _ r) = algebraMap R _ r := by
  ext x
  change op A _ x = r • x
  apply Locally.eqm (sheafy_module F)
  apply (locally_ηm x).mono
  rintro Y f ⟨y,e⟩
  rw [eqn A _ e]
  change ηm F Y (A.act Y (.const _ r) y) = _
  rw [act_const, map_smul, e, map_smul]

def alg (X : D.Test) : C(X.base.space, R) →ₐ[R] Module.End R (VAt F' X) where
  toFun := lin A
  map_zero' := (const A 0).trans (map_zero _)
  map_one' := (const A 1).trans (map_one _)
  map_add' c d := by
    ext x
    change op A (c+d) x = op A c x + op A d x
    apply Locally.eqm (sheafy_module F)
    apply (locally_ηm x).mono
    rintro Y f ⟨y,e⟩
    rw [map_add, eqn A _ e, eqn A _ e, eqn A _ e]
    change ηm F Y (A.act Y (c.comp _ + d.comp _) y) = _
    rw [map_add, LinearMap.add_apply, map_add]
  map_mul' c d := by
    ext x
    change op A (c*d) x = op A c (op A d x)
    apply Locally.eqm (sheafy_module F)
    apply (locally_ηm x).mono
    rintro Y f ⟨y,e⟩
    rw [eqn A _ e, eqn A c (eqn A d e).symm, ← act_mul]
    rfl
  commutes' := const A

end Glue

/-- Continuous action on the sheafification. -/
def sheafified : CAction F' where
  act := Glue.alg A
  natural {X Y} f c x := by
    change resm F' f (Glue.op A c x) = Glue.op A (c.comp (locMap f)) (resm F' f x)
    apply Locally.eqm (sheafy_module F)
    apply (locally_ηm (resm F' f x)).mono
    rintro Z g ⟨z,e⟩
    rw [Glue.eqn A _ e, ← resm_comp_apply]
    rw [← resm_comp_apply] at e
    rw [Glue.eqn A _ e, locMap_comp]
    rfl

@[simp]
theorem sheafified_act_ηm (c) (x : VAt F X) :
    A.sheafified.act X c (ηm F X x) = ηm F X (A.act X c x) := by
  change Glue.op A c _ = _
  simpa using Glue.eqn A c (show ηm F X x = resm F' (𝟙 X) (ηm F X x) from by simp)

theorem compat_toSheafify : A.Compat A.sheafified (toSheafify D.J F) :=
  fun _ c x => (A.sheafified_act_ηm c x).symm

variable {A}

/-- Compatibility is local on inputs. -/
theorem Compat.of_precomp (hH : Presheaf.IsSheaf D.J H) {t : F ⟶ G} {s : G ⟶ H}
    [hs : Presheaf.IsLocallySurjective D.J t] (ht : A.Compat B t)
    (h : A.Compat C (t ≫ s)) : B.Compat C s := by
  intro X c x
  change appm s X _ = C.act X c (appm s X x)
  apply Locally.eqm hH
  apply ((isLocallySurjective_module_iff _).mp hs X x).mono
  rintro Y f ⟨y,e⟩
  rw [resm_appm, resm_act, resm_act, resm_appm, ← e, ← ht.app]
  exact h.app _ _ _

theorem Compat.lift {t : F ⟶ G} (ht : A.Compat B t) (hG : Presheaf.IsSheaf D.J G) :
    A.sheafified.Compat B (sheafifyLift D.J t hG) := by
  apply Compat.of_precomp hG A.compat_toSheafify
  rwa [toSheafify_sheafifyLift]

theorem Compat.map {t : F ⟶ G} (ht : A.Compat B t) :
    A.sheafified.Compat B.sheafified (sheafifyMap D.J t) := by
  apply Compat.of_precomp (sheafy_module G) A.compat_toSheafify
  rw [← toSheafify_naturality]
  exact ht.comp B.compat_toSheafify

end CAction
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
