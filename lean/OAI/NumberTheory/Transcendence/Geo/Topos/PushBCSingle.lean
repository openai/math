module

public import OAI.NumberTheory.Transcendence.Geo.Topos.PushBC
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Underived BC from derived BC

To prove underived BC for a complex of sheaves, suffices derived BC
for the complexes concentrated in degree n with its n-th term there.
-/

public section
namespace OAI.NumberTheory.Transcendence

open Function

variable {X Y X' Y' : Site} {j : Geom X' X} {f : Geom X Y}
    {i : Geom Y' Y} {g : Geom X' Y'} {A : CxSh X} {B : CxSh X} {n : ℤ}

lemma Geom.pushToR_qisoLE (f : Geom X Y) (h : A.IsGE n) :
    (f.pushToR A).QisoLE n :=
  A.augment.qisoLE_push f fun _ => A.intoCochains_qisoLE h _

namespace CxSh

lemma IsLE.pushCx (h : A.IsLE n) (f : Geom X Y) : (f.pushCx A).IsLE n :=
  fun q i hi => (Hom.id A).test_push (.id _) f .trivial i
    (fun U => h.sectionCx (f.overSh U) i hi) q

lemma Hom.push_bijective_term (u : A.Hom B)
    (hu : ∀ p, Bijective ((u.app p).f n))
    (f : Geom X Y) (p) : Bijective (((u.push f).app p).f n) :=
  u.test_push (.id _) f .bij n
    (fun _ => u.onSection_bijective _ n (fun x _ => hu x)) p

end CxSh

namespace Cx

variable {K : Cx} {L : Cx}

private lemma bij_cl (hK : K.IsGE n) (hK' : K.IsLE n) :
    Bijective (K.cl (i := n)) := by
  constructor
  · intro x y h
    exact sub_eq_zero.mp <| (hK.bdry_iff _).mp <|
      (K.cl_eq_cl (hK'.cycle x) (hK'.cycle y)).mp h
  · intro x
    obtain ⟨z,_,rfl⟩ := K.cl_surj x
    exact ⟨_,rfl⟩

private lemma bij_term (hK : K.IsGE n) (hK' : K.IsLE n)
    (hL : L.IsGE n) (hL' : L.IsLE n) {u : K ⟶ₖ L} (h : Bijective (u.H n)) :
    Bijective (u.f n) := by
  rw [← Bijective.of_comp_iff' (bij_cl hL hL')]
  exact (show L.cl ∘ u.f n = u.H n ∘ K.cl from
    funext fun x => (u.H_cl (hK'.cycle x)).symm) ▸ h.comp (bij_cl hK hK')

end Cx

namespace Geom.PushBaseChange

variable (w : i.comp g = f.comp j)

lemma of_single (hlo : A.IsGE n) (hhi : A.IsLE n)
    (p : Y'.pt) (h : Bijective (((bcArrow w A).app p).H n)) :
    Bijective (((pushBcArrow w A).app p).f n) := by
  have l : (j.pullCx A).IsGE n := fun p => hlo _
  have r : (j.pullCx A).IsLE n := fun p => hhi _
  apply Cx.bij_term (hlo.pushCx f _) (hhi.pushCx f _)
    (l.pushCx g _) (r.pushCx g _)
  rw [← Bijective.of_comp_iff' (g.pushToR_qisoLE l p n le_rfl)]
  have e := congrArg (fun k => Bijective (((CxSh.Arrow.app k p).H n)))
    ((j.pullCxArrow A).pushToR w)
  change Bijective ((((g.pushToR _).app p).comp ((pushBcArrow w A).app p)).H n) =
    Bijective ((((bcArrow w A).app p).comp ((f.pushToR _).app (i p))).H n) at e
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at e
  exact e.mpr (h.comp (f.pushToR_qisoLE hlo (i p) n le_rfl))

lemma transfer (u : A.Hom B) (hu : ∀ p, Bijective ((u.app p).f n)) (p : Y'.pt) :
    Bijective (((pushBcArrow w A).app p).f n) ↔ Bijective (((pushBcArrow w B).app p).f n) := by
  rw [← Bijective.of_comp_iff' ((j.pullCxHom u).push_bijective_term (n := n) (fun p => hu _) g p),
    ← Bijective.of_comp_iff _ (u.push_bijective_term hu f (i p))]
  exact iff_of_eq <| congrArg (fun k => Bijective (((CxSh.Arrow.app k p).f n)))
    (pushBcArrow_naturality w u)

lemma of_bc_term (p : Y'.pt)
    (h : Bijective (((bcArrow w ((A.term n).single n)).app p).H n)) :
    Bijective (((pushBcArrow w A).app p).f n) := by
  rw [← transfer w (A.cut n).ι (fun _ => Cx.cut.val_bijective le_rfl),
    transfer w (CxSh.cut.proj A n) (fun _ => Cx.cut.proj_bijective)]
  exact of_single w (AbSh.single.isGE _ _) (AbSh.single.isLE _ _) p h

lemma of_bc_single (h : ∀ n, BaseChange w ((A.term n).single n)) :
    PushBaseChange w A :=
  fun p n => of_bc_term w p (h n p n)

end Geom.PushBaseChange
end OAI.NumberTheory.Transcendence
