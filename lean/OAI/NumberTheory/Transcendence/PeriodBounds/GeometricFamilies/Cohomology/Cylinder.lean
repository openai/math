module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import Mathlib.Topology.UnitInterval
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Geo.QC.Devissage
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway

open TopSite Topology TopologicalSpace Function
open scoped unitInterval

section
attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Hom.rg
  Geom.pushCx

variable {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]

section Interval
open Betti

attribute [local irreducible] CxSh.Arrow.rg in
private lemma compares_single (p : C(I, Unit)) (M : Type) [AddCommGroup M] :
    (map p).Compare (CxSh.const _ (Cx.single 0 M)) := by
  have hx : BettiRegular Unit := .discrete
  have hy : BettiRegular I := .convex (convex_Icc ..)
  refine (Geom.Compare.iff_qiso (.const (map p) (.id _)) rfl
    (fun _ => Cx.Hom.qiso_id)).mpr ?_
  refine (Cx.Hom.qiso_iff_across
    ((constToMiddle M).naturality (TopCat.ofHom p).op).symm
    hx.qiso_constToMiddle hy.qiso_constToMiddle).mpr ?_
  refine (Cx.Hom.qiso_iff_across ((toMiddle M).naturality (TopCat.ofHom p).op).symm
    hx.qiso_toMiddle hy.qiso_toMiddle).mp ?_
  change (Betti.pull M p).Qiso
  have : ContractibleSpace I :=
    (convex_Icc ..).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  obtain ⟨⟨f,g,h,k⟩⟩ := ContractibleSpace.hequiv_unit I
  rw [Subsingleton.elim p f]
  exact pull_qiso_homotopy g h k

private lemma compares_ab (p : C(I, Unit)) (F : AbSh.{0,0} (TopSite Unit)) :
    (map p).Compare (F.single 0) := by
  let u : (AbSh.const _ (F.stalk ())).Hom F :=
    ⟨fun _ => .id _, Sheets.map_from_const fun x => by
      obtain ⟨s,rfl⟩ := ((isCenter_subsingleton ()).bijective F.sheets).surjective x
      exact s.map.global (Sheets.global_const _ _)⟩
  refine (Geom.Compare.of_qiso _ (u.constSingle 0) ?_).mp (compares_single p _)
  intro a
  change (Cx.single.map _ (.id _)).Qiso
  rw [Cx.single.map_id]
  exact Cx.Hom.qiso_id

private lemma bounded_pull {S T : Site.{0}} (g : Geom S T)
    {A : CxSh.{0,0} T} (h : A.Bounded) : (g.pullCx A).Bounded :=
  ⟨h.1.pullCx _, h.2.imp fun _ k p => k (g p)⟩

private lemma compares_interval (p : C(I, Unit)) (A : CxSh.{0,0} (TopSite Unit))
    (h : A.Bounded) :
    (map p).Compare A := by
  let := A.scalarInt
  let := ((map p).pullCx A).scalarInt
  let f := (map p).pullCxArrow A
  refine (CxSh.Arrow.hbc_terms f.linear_int.semi (.id _) h
    (bounded_pull _ h) ?_).qiso bijective_id
  intro i j
  refine (Cx.Hom.Qiso.hbc_id ?_ ((f.linear_int.term i).single 0).rg).isBC j
  exact (compares_ab p _).qiso ((f.term i).single 0) rfl (by
    intro t
    change (Cx.single.map _ (.id _)).Qiso
    rw [Cx.single.map_id]
    exact Cx.Hom.qiso_id)

end Interval

attribute [local irreducible] CxSh.Arrow.rg Geom.pullCx

abbrev dropTime (X : Type) [TopologicalSpace X] := map (ContinuousMap.snd : C(I × X, X))

private lemma dropBC {A : CxSh.{0,0} (TopSite X)} (h : A.Bounded) :
    Geom.BaseChange
      (show (Geom.id _).comp (dropTime X) = (Geom.id _).comp (dropTime X) from rfl) A := by
  let p := dropTime X
  have e : (Geom.id _).comp p = (Geom.id _).comp p := rfl
  intro x
  let z := map (ContinuousMap.const Unit x)
  let t := map (ContinuousMap.const I ())
  let i := map ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))
  have cart : TopCart (Prod.fst : I × X → _) p t (fun _ => ()) :=
    ⟨fun _ => rfl, .id, fun a b _ => ⟨(a,b), rfl, rfl⟩, t.continuous, continuous_const⟩
  have fiber : TopCart i t p z :=
    ⟨fun _ => rfl, .of_comp (i.continuous.prodMk t.continuous) continuous_fst.fst .id,
      fun y _ h => ⟨y.1, Prod.ext rfl h.symm, rfl⟩, p.continuous, z.continuous⟩
  refine Geom.BaseChange.at_horiz (h := e) (fiber.baseChange
    (cart.flip.isProperMap_f t.continuous.isProperMap)
    (cart.flip.isSeparatedMap_f (T2Space.isSeparatedMap t))
    (bounded_pull _ h).1) ?_ ()
  -- paste square for pull to x on id, then square for t.
  have first :
      TopCart z (Geom.id _) (Geom.id _) z := (TopCart.id_horiz z.continuous).flip
  have last : Geom.BaseChange
      (show (Geom.id _).comp t = (Geom.id _).comp t from rfl)
      (z.pullCx A) := fun _ =>
    (Geom.qiso_bcArrow_app_iff _ (isCenter_subsingleton _) (isCenter_subsingleton _)).mpr
      (compares_interval _ _ (bounded_pull _ h))
  have paste := (first.baseChange isProperMap_id injective_id.isSeparatedMap h.1).horiz last
  simpa only [first.geom_comm, fiber.geom_comm] using paste

/-- Sheaf cohomology comparison for cylinder projection.
Proper base change twice reduces this to the interval itself. -/
lemma compares_projection {A : CxSh.{0,0} (TopSite X)} (h : A.Bounded) :
    (dropTime X).Compare A :=
  ((dropBC h).compare_iff h.1).mpr .id

private lemma dropBC_over (j : Geom (TopSite U) (TopSite X))
    {A : CxSh.{0,0} (TopSite U)} (h : A.Bounded) :
    Geom.BaseChange (Geom.id_comp (j.comp (dropTime U))) A := by
  have a := (dropBC h).vert (Geom.BaseChange.id j) h.1
  simpa only [Geom.comp_id] using a

end
section Germ
variable {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
open Filter CxSh
variable {V : Type} [TopologicalSpace V]

-- Adapts Geom.pushGEval_eq_iff; cf. Adelic.GateAmplification.Return.Germ.
private lemma germ_kernel (j : Geom (TopSite U) (TopSite X)) (x : X)
    {A : CxSh.{0,0} (TopSite U)} (i : ℤ) (s t : A.globalCx.E i) :
    (j.pushToStalk A x).f i s = (j.pushToStalk A x).f i t ↔
      ∀ᶠ u in comap j (𝓝 x), (A.globalEval u).f i s = (A.globalEval u).f i t := by
  constructor
  · intro h
    have h0 := ((global_gEval ((j.globalToPush A).f i s)).regAt x).eventuallyEq
      ((global_gEval ((j.globalToPush A).f i t)).regAt x) h
    rw [eventually_comap]
    filter_upwards [h0]
    rintro _ e u rfl
    change (j.pushToStalk A (j u)).f i s = (j.pushToStalk A (j u)).f i t at e
    rw [← j.counit_pushToStalk, Cx.Hom.comp_f, AddMonoidHom.comp_apply, e]
    rfl
  · intro h
    obtain ⟨b, hb, ob, hx⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
    let W : Opens X := ⟨b,ob⟩
    let sec (r : A.globalCx.E i) : ((j.pushCx A).sheets i).Sec W :=
      Sheets.mkSec _ _ (global_gEval ((j.globalToPush A).f i r) W)
    have e : sec s = sec t := ((j.isPush_counit (A.sheets i)).bijective_topSec W).injective (by
      ext u hu
      exact ((Cx.Hom.congr_f (j.counit_pushToStalk A u) s).trans (hb hu.down u rfl)).trans
        (Cx.Hom.congr_f (j.counit_pushToStalk A u) t).symm)
    exact congrArg (fun z => z.app x ⟨hx⟩) e

private lemma germ_map (j : Geom (TopSite U) (TopSite X)) (x : X)
    (k : Geom (TopSite V) (TopSite Y)) (y : Y)
    {A : CxSh.{0,0} (TopSite U)} {B : CxSh.{0,0} (TopSite V)}
    (u : A.Arrow B) (h : Tendsto u.base (comap k (𝓝 y)) (comap j (𝓝 x))) :
    ∃ g, Cx.Hom.comp g (j.toStalk A x) = (k.toStalk B y).comp u.rg := by
  refine Cx.Hom.exists_factor (j.toStalk_surjective_top _ _) ?_
  intro i s t e
  refine (germ_kernel k y i ((u.god.global).f i s) ((u.god.global).f i t)).mpr ?_
  filter_upwards [h.eventually ((germ_kernel j x (A := A.god) i s t).mp e)] with v hv
  exact congrArg ((u.god.app v).f i) hv

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Geom.pushCx Geom.pullCx

variable {j : Geom (TopSite U) (TopSite X)} {k : Geom (TopSite V) (TopSite Y)}
    {x : X} {y : Y}

/-- Sheaf constant coefficients at spaces, in degree 0. -/
abbrev sheep (U : Type) [TopologicalSpace U] : CxSh (TopSite U) :=
  CxSh.const _ (Cx.single 0 ℂ)

abbrev wool (f : Geom (TopSite V) (TopSite U)) :
    (sheep U).Arrow (sheep V) := .const f (.id _)

private abbrev germ (j : Geom (TopSite U) (TopSite X)) (x : X) :=
  (j.Rpush (sheep U)).stalk x

private def Lifts (f : Geom (TopSite V) (TopSite U)) (g : germ j x ⟶ₖ germ k y) :=
  g.comp (j.toStalk (sheep U) x) = (k.toStalk (sheep V) y).comp (wool f).rg

lemma bounded_sheep : (sheep U).Bounded :=
  ⟨⟨0, fun _ => Cx.single.isGE⟩, ⟨0, fun _ => Cx.single.isLE⟩⟩

private lemma Lifts.unique {f : Geom (TopSite V) (TopSite U)}
    {g g' : germ j x ⟶ₖ germ k y} (h : Lifts f g) (h' : Lifts f g') : g = g' :=
  Cx.Hom.ext fun i z => by
    obtain ⟨z,rfl⟩ := j.toStalk_surjective_top (sheep U) x i z
    exact Cx.Hom.congr_f (h.trans h'.symm) z

private lemma lifts_id :
    Lifts (.id _) (Cx.Hom.id (germ j x)) := by
  unfold Lifts
  rw [show wool (Geom.id (TopSite U)) = Arrow.id _ from rfl, Arrow.rg_id]
  simp

private lemma Lifts.comp {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    {l : Geom (TopSite W) (TopSite Z)} {z : Z}
    {f : Geom (TopSite V) (TopSite U)} {g : germ j x ⟶ₖ germ k y}
    {f' : Geom (TopSite W) (TopSite V)} {g' : germ k y ⟶ₖ germ l z}
    (h : Lifts f g) (h' : Lifts f' g') : Lifts (f.comp f') (g'.comp g) := by
  unfold Lifts at *
  rw [show wool (f.comp f') = (wool f').comp (wool f) from rfl, Arrow.rg_comp,
    Cx.Hom.comp_assoc, h, ← Cx.Hom.comp_assoc, h', Cx.Hom.comp_assoc]

private lemma exists_lift (f : Geom (TopSite V) (TopSite U))
    (h : Tendsto f (comap k (𝓝 y)) (comap j (𝓝 x))) :
    ∃ g : germ j x ⟶ₖ germ k y, Lifts f g :=
  germ_map j x k y (wool f) h

abbrev insertTime (U : Type) [TopologicalSpace U] (s : I) :=
  TopSite.map ((ContinuousMap.const U s).prodMk (.id _))

-- Stalk over the same point, but with source crossed with an interval.
private lemma germ_interval :
    ∃ g : germ j x ⟶ₖ germ (j.comp (dropTime U)) x, Lifts (dropTime U) g ∧ g.Qiso :=
  ⟨_, (wool (dropTime U)).toStalk (g := j.comp (dropTime U)) (Geom.id_comp _) _,
    (dropBC_over j bounded_sheep).qiso _ rfl (fun _ => Cx.Hom.qiso_id) x⟩

private lemma Lifts.homotopy (H : Geom (TopSite (I × V)) (TopSite U))
    (h : Tendsto H (comap (k.comp (dropTime V)) (𝓝 y)) (comap j (𝓝 x)))
    (a b : I) {f g : germ j x ⟶ₖ germ k y}
    (hf : Lifts (H.comp (insertTime V a)) f)
    (hg : Lifts (H.comp (insertTime V b)) g)
    (i : ℤ) :
    f.H i = g.H i := by
  obtain ⟨m,hm⟩ := exists_lift H h
  obtain ⟨p,hp,pq⟩ := germ_interval (j := k) (x := y)
  ext z
  obtain ⟨r,hr⟩ := (pq i).surjective (m.H i z)
  suffices ∀ (t : I) (d : germ j x ⟶ₖ germ k y),
      Lifts (H.comp (insertTime V t)) d → d.H i z = r from
    (this a _ hf).trans (this b _ hg).symm
  intro t d hd
  obtain ⟨u,hu⟩ : ∃ u : germ (k.comp (dropTime V)) y ⟶ₖ germ k y, Lifts (insertTime V t) u :=
    exists_lift _ (tendsto_comap_iff.mpr tendsto_comap)
  have pb := hp.comp hu
  rw [show (dropTime V).comp (insertTime V t) = .id _ from geom_ext fun _ => rfl] at pb
  rw [hd.unique (hm.comp hu), Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← hr,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, pb.unique lifts_id, Cx.Hom.id_H]
  rfl

private def snap (t r s : I) : I := max (min t (σ r)) (min s (max t r))

private lemma snap_zero (t s : I) : snap t 0 s = t := by
  simp [snap, min_eq_left (show t ≤ 1 from unitInterval.le_one t)]
private lemma snap_one (t s : I) : snap t 1 s = s := by simp [snap, show s ≤ 1 from unitInterval.le_one s]

private lemma tendsto_snap {R : Type} {l : Filter R} {f : R → I}
    (g : R → I) {t : I} (h : Tendsto f l (𝓝 t)) :
    Tendsto (fun z => snap t (g z) (f z)) l (𝓝 t) := by
  have a := h.min (tendsto_const_nhds (x := t))
  have b := h.max (tendsto_const_nhds (x := t))
  rw [min_self] at a
  rw [max_self] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b
    (fun z => le_max_of_le_right (min_le_min le_rfl (le_max_left ..)))
    (fun z => max_le ((min_le_left ..).trans (le_max_right ..))
       ((min_le_left ..).trans (le_max_left ..)))

/-- Along-side square with cylinder projection. -/
lemma cylinder
    (j : Geom (TopSite U) (TopSite X))
    (k : Geom (TopSite (I × U)) (TopSite (I × X)))
    (h : ∀ t u, k (t,u) = (t,j u))
    (e : (dropTime X).comp k = j.comp (dropTime U)) :
    ((wool (dropTime U)).Rpush j k _ e).Qiso := by
  rintro ⟨t,x⟩
  have inc : Tendsto (insertTime U t) (comap j (𝓝 x)) (comap k (𝓝 (t,x))) :=
    tendsto_comap_iff.mpr ((tendsto_const_nhds.prodMk_nhds tendsto_comap).congr
      fun u => (h _ _).symm)
  obtain ⟨u,hu⟩ := exists_lift _ inc
  let H := TopSite.map (⟨fun z => (snap t z.1 z.2.1, z.2.2),
    by unfold snap; fun_prop⟩ : C(I × (I × U), I × U))
  have tr : Tendsto H (comap (k.comp (dropTime _)) (𝓝 (t,x))) (comap k (𝓝 (t,x))) := by
    rw [tendsto_comap_iff]
    have d : Tendsto (fun z : I × (I × U) => (z.2.1,j z.2.2))
        (comap (k.comp (dropTime _)) (𝓝 (t,x))) (𝓝 (t,x)) :=
      tendsto_comap.congr fun z => h _ _
    have a := (tendsto_snap Prod.fst d.fst_nhds).prodMk_nhds d.snd_nhds
    exact a.congr fun _ => (h _ _).symm
  let f : germ j x ⟶ₖ germ k (t,x) :=
    ((wool (dropTime U)).Rpush j k _ e).app (t,x)
  have hf : Lifts (dropTime U) f := (wool (dropTime U)).toStalk e _
  change f.Qiso
  intro i
  have l := hf.comp hu
  rw [show (dropTime U).comp (insertTime U t) = .id _ from geom_ext fun _ => rfl] at l
  have a : LeftInverse (u.H i) (f.H i) := fun z => by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, l.unique lifts_id, Cx.Hom.id_H]
    rfl
  have r : (f.comp u).H i = (Cx.Hom.id _).H i := by
    apply Lifts.homotopy H tr 0 1
    · rw [show H.comp (insertTime _ 0) = (insertTime U t).comp (dropTime U) from
        geom_ext fun _ => Prod.ext (snap_zero ..) rfl]
      exact hu.comp hf
    · rw [show H.comp (insertTime _ 1) = .id _ from geom_ext fun _ => Prod.ext (snap_one ..) rfl]
      exact lifts_id
  have b : RightInverse (u.H i) (f.H i) := fun z => by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, r, Cx.Hom.id_H]
    rfl
  exact ⟨a.injective, b.surjective⟩

end Germ

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway
