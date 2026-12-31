module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Resm
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Limits
variable {k : Type} [CommRing k] {D : Display k} {R : Type} [Ring R]

-- Universe of modules larger than that of scalars.
scoped instance (priority := low) :
    PreservesFilteredColimits (forget (ModuleCat.{1} R)) := by
  change PreservesFilteredColimits
    (forget₂ (ModuleCat.{1} R) AddCommGrpCat ⋙ forget _)
  infer_instance

-- Shortcut.
instance : HasSheafify D.J (ModuleCat.{1} R) := inferInstance

variable {X Y : D.Test} {F G : D.Testᵒᵖ ⥤ ModuleCat.{1} R}

theorem isSheaf_module_iff :
    Presheaf.IsSheaf D.J F ↔ Presheaf.IsSheaf D.J (F ⋙ forget _) :=
  Presheaf.isSheaf_iff_isSheaf_comp ..

theorem Covering.extm {ι : Type*} {U : ι → D.Test} {f : ∀ i, U i ⟶ X}
    (hf : Covering f) (hF : Presheaf.IsSheaf D.J F) {x y : VAt F X}
    (h : ∀ i, resm F (f i) x = resm F (f i) y) : x = y :=
  hf.ext (isSheaf_module_iff.mp hF) h

theorem Locally.eqm (hF : Presheaf.IsSheaf D.J F) {x y : VAt F X}
    (h : Locally X (fun _ g => resm F g x = resm F g y)) : x = y :=
  Locally.eq (isSheaf_module_iff.mp hF) h

theorem isLocallyInjective_module_iff (t : F ⟶ G) :
    Presheaf.IsLocallyInjective D.J t ↔
      ∀ (X : D.Test) (x y : VAt F X), appm t X x = appm t X y →
        Locally X (fun _ g => resm F g x = resm F g y) :=
  (Presheaf.isLocallyInjective_forget_iff D.J t).symm.trans (isLocallyInjective_iff _)

theorem isLocallySurjective_module_iff (t : F ⟶ G) :
    Presheaf.IsLocallySurjective D.J t ↔
      ∀ (X : D.Test) (x : VAt G X),
        Locally X (fun Y g => ∃ y : VAt F Y, appm t Y y = resm G g x) :=
  (Presheaf.isLocallySurjective_iff_whisker_forget D.J t).trans (isLocallySurjective_iff _)

variable (F)
theorem sheafy_module : Presheaf.IsSheaf D.J (sheafify D.J F) :=
  ((presheafToSheaf D.J _).obj F).property

/-- Sheafification map on sections. -/
noncomputable def ηm (X : D.Test) :
    VAt F X →ₗ[R] VAt (sheafify D.J F) X :=
  appm (toSheafify D.J F) X

variable {F}
@[simp] theorem resm_ηm (f : Y ⟶ X) (x : VAt F X) :
    resm _ f (ηm F X x) = ηm F Y (resm F f x) :=
  resm_appm ..

theorem ηm_eq_iff {x y : VAt F X} :
    ηm F X x = ηm F X y ↔ Locally X (fun _ g => resm F g x = resm F g y) := by
  constructor
  · exact (isLocallyInjective_module_iff (toSheafify D.J F)).mp inferInstance X x y
  · intro h
    exact Locally.eqm (sheafy_module F) (h.mono (fun _ _ e => by rw [resm_ηm, resm_ηm, e]))

theorem locally_ηm (s : VAt (sheafify D.J F) X) :
    Locally X (fun Y g => ∃ y : VAt F Y, ηm F Y y = resm _ g s) :=
  (isLocallySurjective_module_iff _).mp inferInstance X s

@[simp] theorem sheafifyMap_ηm (t : F ⟶ G) (x : VAt F X) :
    appm (sheafifyMap D.J t) X (ηm F X x) = ηm G X (appm t X x) :=
  congrArg (fun u => appm u X x) (toSheafify_naturality D.J t).symm

@[simp] theorem sheafifyLift_ηm (t : F ⟶ G) (hG : Presheaf.IsSheaf D.J G)
    (x : VAt F X) :
    appm (sheafifyLift D.J t hG) X (ηm F X x) = appm t X x :=
  congrArg (fun u => appm u X x) (toSheafify_sheafifyLift D.J t hG)

theorem ext_ηm {t u : sheafify D.J F ⟶ G} (hG : Presheaf.IsSheaf D.J G)
    (h : ∀ (X : D.Test) x, appm t X (ηm F X x) = appm u X (ηm F X x)) : t = u :=
  (sheafifyLift_unique D.J (toSheafify D.J F ≫ u) hG t
    (ext_appm (fun X x => h X x))).trans (sheafifyLift_unique D.J _ hG u rfl).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
