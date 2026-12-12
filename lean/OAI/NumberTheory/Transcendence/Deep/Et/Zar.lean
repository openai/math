module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# From étale to Zariski

Neighborhoods in the étale site give the same filter as
neighborhoods of the center. Sections of constant sheaves are locally constant functions.

We also construct the comparison map of structure sheaves and identify it on opens.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

namespace OverPoint

variable {U V : X.EtChart}

lemma exists_res_iff {x : X.GeomPt} (t : x.Lift U.hom) (i : V ⟶ U) :
    (∃ v : x.Lift V.hom, v.res i = t) ↔ t.up.center ∈ Set.range i.left := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.up.center, rfl⟩
  · intro h
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr h
    exact ⟨⟨s.hom, by rw [← i.w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩

lemma exists_open_of_refine {x : X.GeomPt} (t : x.Lift U.hom) {P : ∀ y : X.GeomPt, y.Lift U.hom → Prop}
    (hloc : ∃ (V : X.EtChart) (v : x.Lift V.hom) (i : V ⟶ U), v.res i = t ∧
      ∀ y u, P y (Lift.res u i)) :
    ∃ W : U.left.Opens, t.up.center ∈ W ∧ ∀ y u, u.up.center ∈ W → P y u := by
  obtain ⟨V, v, i, rfl, h⟩ := hloc
  refine ⟨⟨_, i.left.isOpenMap.isOpen_range⟩, ⟨v.up.center, rfl⟩, ?_⟩
  intro y u hu
  obtain ⟨a, rfl⟩ := (exists_res_iff u i).mpr hu
  exact h y a

lemma exists_open_of_local {P : ∀ y : X.GeomPt, y.Lift U.hom → Prop}
    (hloc : ∀ x t, P x t →
      ∃ (V : X.EtChart) (v : x.Lift V.hom) (i : V ⟶ U), v.res i = t ∧
        ∀ y u, P y (Lift.res u i)) :
    ∃ W : U.left.Opens, ∀ x t, P x t ↔ t.up.center ∈ W := by
  refine ⟨⟨_, isOpen_iUnion (fun W : U.left.Opens =>
    isOpen_iUnion (fun _ : ∀ x t, t.up.center ∈ W → P x t => W.isOpen))⟩, fun x t => ?_⟩
  constructor
  · intro h
    obtain ⟨W, h, e⟩ := exists_open_of_refine t (P := P) (hloc x t h)
    exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨e, h⟩⟩
  · intro h
    obtain ⟨W, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨e, h⟩ := Set.mem_iUnion.mp h
    exact e x t h

lemma lift_center_surjective (f : Y ⟶ X) (y : Y) :
    ∃ (x : X.GeomPt) (t : x.Lift f), t.up.center = y :=
  ⟨_, (ofPoint y).taut f, center_ofPoint y⟩

lemma nonempty_lift_open (x : X.GeomPt) (W : X.Opens) :
    Nonempty (x.Lift W.ι) ↔ x.center ∈ W := by
  rw [nonempty_lift_iff, W.range_ι]
  rfl

lemma Lift.mem {x : X.GeomPt} {W : X.Opens} (t : x.Lift W.ι) : x.center ∈ W :=
  (x.nonempty_lift_open W).mp ⟨t⟩

lemma ball_eq (x : X.GeomPt) : (EtSite X).ball x = comap center (𝓝 x.center) := by
  apply le_antisymm
  · rintro s ⟨t, ht, hsub⟩
    obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp ht
    let W : X.Opens := ⟨u, ho⟩
    exact ⟨Scheme.EtChart.of W.ι, ((x.nonempty_lift_open W).mpr hx).some,
      fun y t => hsub (hu t.mem)⟩
  · rintro s ⟨U, t, hs⟩
    rw [mem_comap]
    refine ⟨_, U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩,
      fun y hy => hs y ((nonempty_lift_iff ..).mpr hy).some⟩

lemma tendsto_center (x : X.GeomPt) : Tendsto center ((EtSite X).ball x) (𝓝 x.center) := by
  rw [ball_eq]; exact tendsto_comap

lemma exists_global_open {P : X.GeomPt → Prop}
    (h : ∀ x, P x → ∀ᶠ y in (EtSite X).ball x, P y) :
    ∃ W : X.Opens, ∀ x, P x ↔ x.center ∈ W := by
  let s := {u | ∀ x : X.GeomPt, x.center = u → P x}
  refine ⟨⟨interior s, isOpen_interior⟩, fun x => ⟨fun hx => mem_interior_iff_mem_nhds.mpr ?_,
    fun hx => (interior_subset (s := s) hx) x rfl⟩⟩
  have he := h x hx
  rw [ball_eq, eventually_comap] at he
  exact he

end OverPoint

namespace EtSite

open OverPoint
variable {U : X.EtChart} {A : X.GeomPt → Type*} {B : X.GeomPt → Type*}
  {a : Sheets (S := EtSite X) A} {b : Sheets (S := EtSite X) B}

lemma eq_open {s r : (EtSite X).Fam A U} (hs : a.Good s) (hr : a.Good r) :
    ∃ W : U.left.Opens, ∀ x t, s x t = r x t ↔ t.up.center ∈ W :=
  exists_open_of_local fun _ t h => a.local_eq hs hr t h

lemma eq_global_open {s r : ∀ x, A x} (hs : a.Global s) (hr : a.Global r) :
    ∃ W : X.Opens, ∀ x, s x = r x ↔ x.center ∈ W := by
  refine exists_global_open fun x e => ?_
  obtain ⟨U, ⟨t⟩⟩ := (EtSite X).inhabited x
  obtain ⟨V, v, _, _, h⟩ := a.local_eq (hs U) (hr U) t e
  exact ⟨V, v, h⟩

lemma range_open {f : ∀ x, A x → B x} (hf : a.Map b f) {s : (EtSite X).Fam B U}
    (hs : b.Good s) :
    ∃ W : U.left.Opens, ∀ x t, s x t ∈ Set.range (f x) ↔ t.up.center ∈ W := by
  apply exists_open_of_local
  rintro x t ⟨c, h⟩
  obtain ⟨V, v, i, rfl, r, hr, rfl⟩ := a.exists_good_over t c
  obtain ⟨D, d, j, rfl, e⟩ := b.local_eq (hf hr) (hs.res i) v h
  exact ⟨D, d, j ≫ i, (EtSite X).map_comp .., fun y u =>
    ⟨_, (e y u).trans (congrArg (s y) ((EtSite X).map_comp ..).symm)⟩⟩

lemma range_global_open {f : ∀ x, A x → B x} (hf : a.Map b f) {s : ∀ x, B x}
    (hs : b.Global s) :
    ∃ W : X.Opens, ∀ x, s x ∈ Set.range (f x) ↔ x.center ∈ W :=
  exists_global_open fun x => hf.range_wholeAt (hs.wholeAt x)

variable {K : Type*}

lemma const_good (U : X.EtChart) (f : LocallyConstant U.left K) :
    (Sheets.const (EtSite X) K).Good (U := U) (fun _ t => f t.up.center) := by
  refine Sheets.locality _ (fun x t => ?_)
  let W : U.left.Opens := ⟨_, f.isLocallyConstant.isOpen_fiber (f t.up.center)⟩
  obtain ⟨v, hv⟩ := t.refine_open W rfl
  refine ⟨_, v, _, hv, (Sheets.global_const _ (f t.up.center) _).congr fun y u => ?_⟩
  exact u.up.center.property.symm

lemma const_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → K) :
    (Sheets.const (EtSite X) K).Good (U := U) s ↔
      ∃ f : LocallyConstant U.left K, ∀ x t, s x t = f t.up.center := by
  refine ⟨?_, fun ⟨f, hf⟩ => (const_good U f).congr (fun x t => (hf x t).symm)⟩
  intro hs
  choose W hW using fun k : K => eq_open hs (Sheets.global_const (EtSite X) k U)
  choose x t h using lift_center_surjective U.hom
  let f y := s (x y) (t y)
  have e (k : K) (y) : f y = k ↔ y ∈ W k := by
    rw [show f y = s _ (t y) from rfl, hW, h]
  have hf : IsLocallyConstant f := IsLocallyConstant.iff_isOpen_fiber.mpr fun k => by
    rw [show f ⁻¹' {k} = ↑(W k) from Set.ext (e k)]
    exact (W k).isOpen
  exact ⟨⟨f,hf⟩, fun _ _ => (hW _ _ _).mpr ((e _ _).mp rfl)⟩

lemma const_global (f : LocallyConstant X K) :
    (Sheets.const (EtSite X) K).Global (fun x => f x.center) :=
  fun U => (const_good U (f.comap U.hom.cts)).congr
    (fun _ t => congrArg f t.apply_center_up)

lemma const_global_iff (s : X.GeomPt → K) :
    (Sheets.const (EtSite X) K).Global s ↔
      ∃ f : LocallyConstant X K, ∀ x, s x = f x.center := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (const_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f, fun x => hf x ⟨x.hom, Category.comp_id _⟩⟩
  · rintro ⟨f, h⟩
    rw [funext h]
    exact const_global f

lemma const_global_preconnected [PreconnectedSpace X] (s : X.GeomPt → K)
    (hs : (Sheets.const (EtSite X) K).Global s) (x y : X.GeomPt) : s x = s y := by
  obtain ⟨f, hf⟩ := (const_global_iff s).mp hs
  rw [hf, hf]
  exact f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _

def constSecEquiv (U : X.EtChart) :
    LocallyConstant U.left K ≃ (Sheets.const (EtSite X) K).Sec U :=
  Equiv.ofBijective (fun f => Sheets.mkSec _ _ (const_good U f)) ⟨fun _ _ e => by
    ext y
    obtain ⟨x, t, rfl⟩ := lift_center_surjective U.hom y
    exact congrArg (fun s => s.app x t) e, fun s => by
    obtain ⟨f, hf⟩ := (const_good_iff _).mp s.good
    exact ⟨f, by ext x t; exact (hf x t).symm⟩⟩

@[simp] lemma constSecEquiv_apply (U : X.EtChart) (f : LocallyConstant U.left K)
    (x : X.GeomPt) (t : x.Lift U.hom) :
    constSecEquiv U f x t = f t.up.center := rfl

def constGlobalEquiv (X : Scheme.{0}) :
    LocallyConstant X K ≃ (Sheets.const (EtSite X) K).Sections :=
  Equiv.ofBijective (fun f => Sheets.mkGlobal _ _ (const_global f)) ⟨fun _ _ e => by
    ext y
    obtain ⟨x, rfl⟩ := center_surjective y
    exact congrArg (fun s => s.app x ()) e, fun s => by
    obtain ⟨f, hf⟩ := (const_global_iff _).mp s.isGlobal
    exact ⟨f, by ext x; exact (hf x).symm⟩⟩

@[simp] lemma constGlobalEquiv_apply (X : Scheme.{0}) (f : LocallyConstant X K)
    (x : X.GeomPt) (u : Unit) :
    constGlobalEquiv X f x u = f x.center := rfl

lemma const_map_preconnected [PreconnectedSpace X] {L : Type*}
    {f : X.GeomPt → K → L}
    (hf : (Sheets.const (EtSite X) K).Map (Sheets.const (EtSite X) L) f)
    (x y : X.GeomPt) : f x = f y :=
  funext fun k => const_global_preconnected _ (hf.global (Sheets.global_const _ k)) x y

/-- Projection to the Zariski site. -/
abbrev zar (X : Scheme.{0}) : Geom (EtSite X) (TopSite X) :=
  Geom.ofTendsto tendsto_center

@[simp] lemma zar_pt (x : X.GeomPt) : zar X x = x.center := rfl

lemma zar_naturality (f : X ⟶ Y) :
    (zar Y).comp (map f) = (TopSite.map f.cts).comp (zar X) :=
  TopSite.geom_ext fun _ => rfl

/-- Open chart gives the pullback of an open. -/
def zarOpen (W : X.Opens) :
    ((zar X).over W).Sec (Scheme.EtChart.of W.ι) :=
  Sheets.mkSec _ (fun _ t => ⟨t.mem⟩) trivial

lemma zarOpen_bijective (W : X.Opens) (x : X.GeomPt) :
    Function.Bijective (zarOpen W x) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun h => ⟨((x.nonempty_lift_open W).mpr h.down).some, rfl⟩⟩

end EtSite

open OverPoint

namespace OverPoint.Lift

set_option backward.isDefEq.respectTransparency false in
lemma germ_appLE {f : Y ⟶ X} [StrictUniqueLift f] {x : X.GeomPt} (t : x.Lift f)
    (W : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(X, W)) (hx : x.center ∈ W) :
    t.germ (f.appLE W ⊤ h s) = x.ofOs (X.germOs W _ hx s) := by
  induction x, t using Lift.induction with
  | taut y =>
    apply (y.bijective_mapO f).injective
    rw [germ_taut, ← y.ofOs_germOs_top, ← RingHom.comp_apply (y.mapO f),
      ofOs_naturality, RingHom.comp_apply, Scheme.Hom.mapOs'_germOs]
    exact congrArg _ (Y.germOs_res (homOfLE h) _ trivial _)

set_option backward.isDefEq.respectTransparency false in
lemma germ_topIso {x : X.GeomPt} {W : X.Opens} (t : x.Lift W.ι) (s : Γ(X, W)) :
    t.germ (W.topIso.inv s) = x.ofOs (X.germOs W _ t.mem s) := by
  erw [← t.germ_appLE W (fun y _ => y.property), W.ι_appLE]
  rfl

end OverPoint.Lift

namespace EtO

/-- Map from Zariski to étale structure sheaf. On stalks
this is the canonical faithfully flat map to the strict henselization. -/
abbrev zar (X : Scheme.{0}) : RingSh.Map (EtSite.zar X) X.𝒪 (EtO X) where
  stalk x := x.ofOs
  good := (EtSite.zar X).from_pull (by
    intro W s
    obtain ⟨r, rfl⟩ := (X.secEquiv W).surjective s
    intro U u _
    have h : ⊤ ≤ U.hom ⁻¹ᵁ W := by
      intro y _
      obtain ⟨y, rfl⟩ := center_surjective y
      exact (u _ (y.taut U.hom)).down
    exact ⟨U.hom.appLE W ⊤ h r, fun x t =>
      (t.germ_appLE W h r (u x t).down).symm⟩)

lemma zar_stalk (x : X.GeomPt) : zar X x = x.ofOs := rfl

lemma zar_naturality (f : X ⟶ Y) (s : Y.𝒪.Raw) :
    (map f).rawMap ((zar Y).rawMap s) = (zar X).rawMap (f.map𝒪.rawMap s) :=
  funext fun x => DFunLike.congr_fun (x.ofOs_naturality f) (s (f x.center))

lemma zar_sec (W : X.Opens) (s : Γ(X, W)) :
    (zar X).sec (EtSite.zarOpen W) (X.secEquiv W s) =
      secEquiv (Scheme.EtChart.of W.ι) (W.topIso.inv s) := by
  ext x t
  exact (t.germ_topIso s).symm

lemma zar_sec_bijective (W : X.Opens) :
    Function.Bijective ((zar X).sec (EtSite.zarOpen W)) := by
  let e : X.𝒪.Sec W ≃ (EtO X).Sec (Scheme.EtChart.of W.ι) :=
    ((X.secEquiv W).symm.toEquiv.trans
      (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso W.topIso.inv))).trans
      (secEquiv (Scheme.EtChart.of W.ι)).toEquiv
  refine (show ⇑((zar X).sec (EtSite.zarOpen W)) = e by
    funext t
    obtain ⟨s, rfl⟩ := (X.secEquiv W).surjective t
    change _ = secEquiv (Scheme.EtChart.of W.ι) (W.topIso.inv ((X.secEquiv W).symm (X.secEquiv W s)))
    rw [zar_sec, RingEquiv.symm_apply_apply]) ▸ ?_
  exact e.bijective

lemma zar_rawMap_apply (s : X.Raw) (x : X.GeomPt) :
    (zar X).rawMap s x = x.locPoint.eval s :=
  (Scheme.pt.eval_def' _ _ x.support_locPoint _).symm

lemma regularCenter (X : Scheme.{0}) :
    RegularCenter (EtO X) (fun x => x.locPoint) where
  tendsto x := by simp only [support_locPoint]; exact x.tendsto_center
  wholeAt x s hs := by
    rw [support_locPoint] at hs
    obtain ⟨W, hx, r, hr⟩ := hs
    obtain ⟨t⟩ := (x.nonempty_lift_open W).mpr hx
    refine ⟨Scheme.EtChart.of W.ι, t, W.topIso.inv r, fun y v => ?_⟩
    rw [Lift.germ_topIso, ← hr y.center v.mem]
    exact (zar_rawMap_apply ..).symm

lemma regular_geom (X : Scheme.{0}) :
    (regularCenter X).geom = EtSite.zar X :=
  TopSite.geom_ext fun x => x.support_locPoint

lemma regular_rawMap (X : Scheme.{0}) :
    (regularCenter X).ringMap.rawMap = (zar X).rawMap :=
  RingHom.ext fun s => funext fun x => (zar_rawMap_apply s x).symm

end EtO
end OAI.NumberTheory.Transcendence
