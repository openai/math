module

import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Geo.Log.Open

/-!
# Zariski Mayer–Vietoris

An induction lemma for comparing theories with open Mayer–Vietoris.
And open Mayer–Vietoris for naive de Rham.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Deligne

variable {S : Scheme.{0}} {F : (SFT S)ᵒᵖ ⥤ Cx} {G : (SFT S)ᵒᵖ ⥤ Cx}

structure OpenMV (F : (SFT S)ᵒᵖ ⥤ Cx) : Prop where
  square {X Y Z W : SFT S} {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}
    (e : IsOpenExcision i.hom f.hom) (h : IsPullback a.hom b.hom i.hom f.hom) :
    Cx.IsCart (F.map i.op) (F.map f.op) (F.map a.op) (F.map b.op)

lemma MV.openMV (h : MV F) : OpenMV F :=
  ⟨fun e => h.square (.inr e)⟩

lemma OpenMV.fiber (u : Cx.NatX F G) (hF : OpenMV F) (hG : OpenMV G) : OpenMV u.fiberX where
  square e h := Cx.IsCart.fibers (u.naturality _).symm (u.naturality _).symm
    (u.naturality _).symm (u.naturality _).symm (hF.square e h) (hG.square e h)

section Smooth

variable {K : Type} [Field K] {P : (SchFT K)ᵒᵖ ⥤ Cx} {Q : (SchFT K)ᵒᵖ ⥤ Cx}

lemma OpenMV.smooth_acyclic (hp : OpenMV P)
    (h : ∀ Y : SchFT K, Smooth Y.π → IsQuasiProjective Y.π → (P.obj (op Y)).Acyclic)
    (X : SchFT K) [Smooth X.π] : (P.obj (op X)).Acyclic := by
  apply (Cx.iso_qiso (asIso (P.map (X.openImm ⊤).op))).acyclic_iff.mpr
  have sm (U) : Smooth (X.openSub U).π := by
    rw [← (X.openImm U).over]
    infer_instance
  have aff (U : X.X.Opens) (hU : IsAffineOpen U) : IsQuasiProjective (X.openSub U).π := by
    have : IsAffine (X.openSub U).X := hU
    exact IsQuasiProjective.of_affine _
  refine compact_open_induction_on (P := fun U => (P.obj (op (X.openSub U))).Acyclic)
    ⊤ isCompact_univ (h _ (sm _) (aff _ (isAffineOpen_bot _))) ?_
  rintro U _ ⟨V,hV⟩ ih
  have := aff V hV
  have qp : IsQuasiProjective (X.openSub (U ⊓ V)).π := by
    rw [← (X.openIncl (inf_le_right : U ⊓ V ≤ V)).over]
    let f := X.openIncl (inf_le_right : U ⊓ V ≤ V)
    have : IsOpenImmersion f.hom := inferInstanceAs (IsOpenImmersion (X.X.homOfLE inf_le_right))
    have : IsQuasiProjective f.hom := .of_isImmersion _
    infer_instance
  have cart := hp.square (i := X.openIncl le_sup_left) (f := X.openIncl le_sup_right)
    (a := X.openIncl inf_le_left) (b := X.openIncl inf_le_right)
    (IsOpenExcision.union U V) (isPullback_opens_inf_le le_sup_left le_sup_right)
  intro n
  exact ⟨fun _ _ => cart.joint_inj (sub_add_cancel n 1) (h _ (sm _) qp _)
    ((ih n).elim ..) ((h _ (sm V) ‹_› n).elim ..)⟩

lemma OpenMV.smooth_qiso (u : Cx.NatX P Q) (hp : OpenMV P) (hq : OpenMV Q)
    (h : ∀ Y : SchFT K, Smooth Y.π → IsQuasiProjective Y.π → (u.app (op Y)).Qiso)
    (X : SchFT K) [Smooth X.π] : (u.app (op X)).Qiso :=
  Cx.fiber.acyclic_iff.mp ((hp.fiber u hq).smooth_acyclic
    (fun Y hY kY => Cx.fiber.acyclic_iff.mpr (h Y hY kY)) X)

end Smooth
end Deligne

private lemma excises_open {X Y Z W : Scheme.{0}}
    {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}
    (e : IsOpenExcision i f) (h : IsPullback a b i f) :
    Excises a b i f := by
  have := e.left
  have := e.right
  have : IsOpenImmersion b := MorphismProperty.of_isPullback h e.left
  refine ⟨fun w => congrArg (fun u : W ⟶ X => u w) h.w,
    i.isOpenEmbedding.injective, b.isOpenEmbedding.injective,
    Scheme.exists_preimage_of_isPullback h, fun x hx => ?_⟩
  have k : X.ptRes x ∉ Set.range i.pt := by
    rwa [Scheme.pt.mem_range_pt_iff, Scheme.pt.support_ptRes]
  obtain ⟨y,hy,-⟩ := e.lifts _ k
  have eq : f y.support = x := by rw [← Scheme.pt.support_pt, hy, Scheme.pt.support_ptRes]
  exact ⟨_,eq, fun _ g => f.isOpenEmbedding.injective (g.trans eq.symm)⟩

namespace Geo
open Deligne

variable [TopSite.LocalSlice.{0,0}] {K : Type} [CommRing K]
local notation "Ω" K:arg => DiffSpace.deRham.coeffs (naiveSpaces K)


private lemma naiveData {X Z : SchFT K} (i : Z ⟶ X) [IsOpenImmersion i.hom] (p n) :
    Function.Bijective (((Ω K).map i).dataMap p n) :=
  TopSite.LocalSlice.dataMap (X := X.X) (Y := Z.X) ((Ω K).map i)
    i.hom.isOpenEmbedding.isLocalHomeomorph (naive_bijective_stalk_open i) p n

lemma openMV_N : OpenMV (N K) where
  square {X Y Z W i f a b} e h := by
    have := e.left
    have := e.right
    have : IsOpenImmersion b.hom := MorphismProperty.of_isPullback h e.left
    have comm : ((Ω K).map a).comp ((Ω K).map i) =
        ((Ω K).map b).comp ((Ω K).map f) := by
      rw [← Coeffs.map_comp, ← Coeffs.map_comp, (SFT.isPullback_of_hom h).w]
    exact .of_shortExact (CxSh.Arrow.shortExact_rg comm (excises_open e h)
      (naiveData i) (fun y _ => naiveData f y) (naiveData b))

end Geo
end OAI.NumberTheory.Transcendence
