module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendExact
public import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-!
# Extension from good pairs: descent

Bounded below, valuation-locally `unit` is a quasi-isomorphism.
Hence `fullUnit` is a quasi-isomorphism for MV presheaves in characteristic zero.

Moreover, if two presheaves on good pairs are related (on cohomology) by
base change of scalars (a field extension), then

* so are their extensions to all schemes, and
* if `unit` is a quasi-isomorphism for one then also for the other.

Finally, comparison over extensions of the ground field.
-/

public section
open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Cx

lemma BoundedBelowF.comp {I : Type*} [Category* I] {J : Type*} [Category* J]
    {F : J ⥤ Cx} (h : BoundedBelowF F) (G : I ⥤ J) :
    BoundedBelowF (G ⋙ F) :=
  h.imp fun _ H i => H (G.obj i)


lemma Hom.HBC.qiso_iff {R S : Type*} [Field R] [Field S] {σ : R →+* S}
    {X : Cx} {Y : Cx} {X' : Cx} {Y' : Cx}
    [X.Scalar R] [Y.Scalar S] [X'.Scalar R] [Y'.Scalar S]
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}
    (hf : f.HBC σ) (hg : g.HBC σ) (ha : a.Linear R) (hb : b.Linear S)
    (sq : b.comp f = g.comp a) :
    a.Qiso ↔ b.Qiso :=
  forall_congr' fun n =>
    (IsBC.map_bijective_iff (f := f.HSemilinear hf.semi n) (g := g.HSemilinear hg.semi n)
      (a := a.HLinear ha n) (b := b.HLinear hb n)
      (hf.isBC n) (hg.isBC n) (fun x => by
        simp only [HSemilinear_apply,HLinear_apply, ← AddMonoidHom.comp_apply, ← comp_H, sq])).symm

end Cx

namespace Deligne

variable {K : Type} [Field K] {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SNC K)ᵒᵖ ⥤ Cx}
  {F : (SchFT K)ᵒᵖ ⥤ Cx}

lemma qiso_assoc_unit (h : Cx.BoundedBelowF P) :
    (assocMap (unit P)).Qiso :=
  qiso_assoc_unit_of_augment _ ((associated P).augment_qiso
    (h.imp fun _ k => (valSite K).assocCx_isGE P k))


lemma qiso_unit_iff {a : Cx.NatX P Q} (ha : a.Qiso) :
    (unit P).Qiso ↔ (unit Q).Qiso :=
  forall_congr' fun W =>
    Cx.qiso_iff_square (congrArg (fun b => Cx.NatX.app b W) (unit_naturality a).symm)
      (ha W) (extendMap_qiso ha _)

variable [RatioBlowup] [ValDensity] [CharZero K]

lemma MV.qiso_fullUnit (h : MV F) (hf : Cx.BoundedBelowF F) : (fullUnit F).Qiso := by
  apply h.val_qiso _ (mv_extend _) hf (extend_boundedBelow (hf.comp _))
  rw [restrict_fullUnit]
  exact qiso_assoc_unit (hf.comp _)

lemma MV.qiso_unit (h : MV F) (hf : Cx.BoundedBelowF F) :
    (unit (restrictBasis F)).Qiso := by
  rw [← restrict_fullUnit]
  exact fun _ => h.qiso_fullUnit hf _


attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SnPair.openF
attribute [local irreducible] extend extendMap unit

variable {R S : Type*} [Field R] [Field S] {η : R →+* S} [Cx.ScalarF R P]

lemma extendMap_hbc [Cx.ScalarF S Q] {a : Cx.NatX P Q}
    (hp : Cx.BoundedBelowF P) (hq : Cx.BoundedBelowF Q) (ha : a.HBC η) :
    (extendMap a).HBC η :=
  (mv_extend P).hbc_of_square (mv_extend Q) (extend_boundedBelow hp)
    (extend_boundedBelow hq) _ (extendMap_semilinear ha.semi) (unit P) (unit Q)
    (unit_linear _) (unit_naturality a).symm (qiso_assoc_unit hp) (qiso_assoc_unit hq) ha

lemma qiso_unit_iff_hbc [Cx.ScalarF S Q] {a : Cx.NatX P Q}
    (hp : Cx.BoundedBelowF P) (hq : Cx.BoundedBelowF Q) (ha : a.HBC η) :
    (unit P).Qiso ↔ (unit Q).Qiso :=
  forall_congr' fun W => (ha W).qiso_iff (extendMap_hbc hp hq ha _)
    (unit_linear _ W) (unit_linear _ W)
    (congrArg (fun b => Cx.NatX.app b W) (unit_naturality a).symm)


attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor
attribute [local irreducible] extendOver

variable {L : Type} [Field L] {N : (SNC L)ᵒᵖ ⥤ Cx} {σ : K →+* L}

lemma extendOver_hbc [Cx.ScalarF S N] {a : BasisOver σ P N}
    (hp : Cx.BoundedBelowF P) (hn : Cx.BoundedBelowF N) (ha : a.HBC η)
    (qn : (unit N).Qiso) :
    (extendOver σ a).HBC η :=
  (mv_extend P).hbc_of_square ((mv_extend N).baseChange _)
    (extend_boundedBelow hp) ((extend_boundedBelow hn).comp _)
    _ (extendOver_semilinear ha.semi) (unit P)
    ((unit N).whisker (SnPair.baseChangeFunctor (Sp.map σ)).op)
    (fun _ => unit_linear (R := S) N _)
    (Cx.NatX.ext fun W => (extendOver_unit a W.unop).symm)
    (qiso_assoc_unit hp) ((valSite K).assocMap_qiso (fun _ => qn _)) ha

lemma qiso_unit_of_over_hbc [Cx.ScalarF S N] {a : BasisOver σ P N}
    (hp : Cx.BoundedBelowF P) (hn : Cx.BoundedBelowF N) (ha : a.HBC η)
    (qn : (unit N).Qiso) :
    (unit P).Qiso :=
  fun W => ((ha W).qiso_iff (extendOver_hbc hp hn ha qn _)
    (unit_linear _ W) (unit_linear _ _) (extendOver_unit a W.unop).symm).mpr (qn _)


omit [Cx.ScalarF R P] in
lemma extendOver_qiso {a : BasisOver σ P N}
    (hp : Cx.BoundedBelowF P) (hn : Cx.BoundedBelowF N) (ha : a.Qiso)
    (qn : (unit N).Qiso) :
    (extendOver σ a).Qiso :=
  (mv_extend P).qiso_of_square ((mv_extend N).baseChange _)
    (extend_boundedBelow hp) ((extend_boundedBelow hn).comp _) _
    (unit P) ((unit N).whisker (SnPair.baseChangeFunctor (Sp.map σ)).op)
    (Cx.NatX.ext fun W => (extendOver_unit a W.unop).symm)
    (qiso_assoc_unit hp) ((valSite K).assocMap_qiso (fun _ => qn _)) ha

end Deligne
end OAI.NumberTheory.Transcendence
