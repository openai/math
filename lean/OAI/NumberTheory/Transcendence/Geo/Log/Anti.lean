module

public import OAI.NumberTheory.Transcendence.Geo.Log.HolSpace
public import OAI.NumberTheory.Transcendence.Geo.An.HolConj
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Holomorphic forms: conjugated pullback along an antiholomorphic map
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence

open Analytic HolRing

lemma Analytic.HolRing.pd_conjOp {ι : Type} [Fintype ι] (i : ι)
    (p : (ι → ℂ) → ℂ) :
    pd i (conjOp p) = conjOp (pd i p) := by
  classical
  funext x
  rw [pd_eq]
  change _ = star (pd i p (star x))
  rw [pd_eq]
  by_cases hp : DifferentiableAt ℂ p (star x)
  · have h := hp.hasFDerivAt.star_star
    rw [star_star] at h
    change HasFDerivAt (conjOp p) _ _ at h
    rw [h.fderiv]
    change star (fderiv ℂ p (star x) (star (Pi.single i 1))) = _
    rw [Pi.star_single, star_one]
  · have h : ¬ DifferentiableAt ℂ (conjOp p) x := by
      intro hx
      exact hp ((conjOp_conjOp p) ▸ (show DifferentiableAt ℂ (conjOp (conjOp p)) _ from
        hx.star_star))
    simp [fderiv_zero_of_not_differentiableAt, hp, h]

lemma Diff.allows_anti {A B : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
    [CommRing B] [Algebra ℂ B] [HolRing B]
    {g : A →+* B} (h : IsAntiHom g) {P : Prelog A} {Q : Prelog B}
    (φ : P.Hom Q g) :
    (hol P).Allows (hol Q) φ := by
  refine .of_raw ?_ (fun _ => False.elim) ?_
  · rintro _ ⟨c, rfl⟩; exact ⟨_, (h.commutes c).symm⟩
  · rintro _ _ x _ ⟨p, hp, rfl, rfl⟩
    refine ⟨_, ?_, (h.map_op p x).symm, ?_⟩
    · change AnalyticAt ℂ (conjOp p) (fun i => value (g (x i)))
      simp only [h.value_apply]
      exact analyticAt_conjOp hp
    exact funext fun i => by rw [pd_conjOp]; exact (h.map_op (pd i p) x).symm

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RingSh (TopSite X)} [∀ x : X, Algebra ℂ (A x)] [∀ x : X, HolRing (A x)] [A.IsHol]
  {B : RingSh (TopSite Y)} [∀ x : Y, Algebra ℂ (B x)] [∀ x : Y, HolRing (B x)] [B.IsHol]
  {P : PrelogSh A} {Q : PrelogSh B}
  {f : C(Y, X)} {g : RingSh.Map (TopSite.map f) A B}

lemma DiffSh.allows_anti (h : g.IsAnti) (φ : P.Map Q g) :
    (hol P).Allows (hol Q) φ :=
  fun y => Diff.allows_anti (h y) (φ.stalk y)

namespace DiffSpace

def antiMap (h : g.IsAnti) (φ : P.Map Q g) : hol Q ⟶ hol P :=
  ⟨φ.bundle.arrow, DiffSh.allows_anti h φ⟩

lemma antiMap_scalar (h : g.IsAnti) (φ : P.Map Q g) :
    (holScalar P).Maps (holScalar Q) (starRingEnd ℂ) (antiMap h φ) := by
  intro c
  ext y
  exact (h y).commutes c

end DiffSpace
end

namespace Analytic.PlotCat

variable {X Y Z : PlotCat.{0} .hol}

def antiSpace (f : C(X, Y)) (hf : ∀ x, AntiAt f x) :
    X.holSpace ⟶ Y.holSpace :=
  DiffSpace.antiMap (HolSheaf.antiMap_isAnti f hf) (PrelogSh.unitsMap _)

lemma antiSpace_base (f : C(X, Y)) (hf : ∀ x, AntiAt f x) :
    (antiSpace f hf).arrow.base = TopSite.map f := rfl

lemma antiSpace_scalar (f : C(X, Y)) (hf : ∀ x, AntiAt f x) :
    Y.holScalar.Maps X.holScalar (starRingEnd ℂ) (antiSpace f hf) :=
  DiffSpace.antiMap_scalar _ _

lemma antiSpace_comp (f : C(X, Y)) (hf : ∀ x, AntiAt f x)
    (g : C(Y, Z)) (hg : ∀ y, AntiAt g y) :
    antiSpace f hf ≫ antiSpace g hg =
      Hom.holSpace (⟨g.comp f, fun x => (hg _).comp (hf x)⟩ : X ⟶ Z) := by
  apply DiffSpace.hom_ext
  apply PLRingSh.Arrow.ext_inj
  · exact PrelogSh.units_injective _
  · exact (TopSite.map_comp g f).symm
  · intro s; funext x
    exact (HolOs.pull_anti_comp _ (hf x) _ (hg _) _).symm

lemma antiSpace_comp_hol (f : X ⟶ Y) (g : C(Y, Z)) (hg : ∀ y, AntiAt g y) :
    f.holSpace ≫ antiSpace g hg =
      antiSpace (g.comp f.toContinuousMap) (fun x => (hg _).comp_hol (f.regAt' x)) := by
  apply DiffSpace.hom_ext
  apply PLRingSh.Arrow.ext_inj
  · exact PrelogSh.units_injective _
  · exact (TopSite.map_comp g f.toContinuousMap).symm
  · intro s; funext x
    exact (HolOs.antiPull_comp_hol _ (f.regAt' x) _ (hg _) _).symm

lemma antiSpace_comp_anti (f : C(X, Y)) (hf : ∀ x, AntiAt f x) (g : Y ⟶ Z) :
    antiSpace f hf ≫ g.holSpace =
      antiSpace (g.toContinuousMap.comp f)
        (fun x => (g.regAt' (f x)).comp_anti (hf x)) := by
  apply DiffSpace.hom_ext
  apply PLRingSh.Arrow.ext_inj
  · exact PrelogSh.units_injective _
  · exact (TopSite.map_comp g.toContinuousMap f).symm
  · intro s; funext x
    exact (HolOs.antiPull_comp_anti _ (hf x) _ (g.regAt' _) _).symm

attribute [local irreducible] holSpace Hom.holSpace antiSpace

lemma antiSpace_congr {f g : C(X, Y)} {hf : ∀ x, AntiAt f x} {hg : ∀ x, AntiAt g x}
    (h : ∀ x, f x = g x) :
    antiSpace f hf = antiSpace g hg := by cases ContinuousMap.ext h; rfl

lemma antiSpace_square {W : PlotCat.{0} .hol}
    (f : W ⟶ Y) (g : C(Y, Z)) (hg : ∀ y, AntiAt g y)
    (u : C(W, X)) (hu : ∀ w, AntiAt u w) (v : X ⟶ Z)
    (h : ∀ w, g (f w) = v (u w)) :
    f.holSpace ≫ antiSpace g hg = antiSpace u hu ≫ v.holSpace := by
  rw [antiSpace_comp_hol, antiSpace_comp_anti]
  exact antiSpace_congr h

lemma antiSpace_inv (f : C(X, Y)) (hf : ∀ x, AntiAt f x)
    (g : C(Y, X)) (hg : ∀ y, AntiAt g y) (h : ∀ x, g (f x) = x) :
    antiSpace f hf ≫ antiSpace g hg = 𝟙 _ := by
  rw [antiSpace_comp]
  exact (congrArg Hom.holSpace (hom_ext (g := 𝟙 X) h)).trans (holSpaces.map_id X)

end Analytic.PlotCat
end OAI.NumberTheory.Transcendence
