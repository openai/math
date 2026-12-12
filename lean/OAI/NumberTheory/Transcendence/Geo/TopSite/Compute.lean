module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Compute cohomology via soft or flabby resolutions

One can use either kind of complex (with paracompactness for soft)
for global cohomology, and flabby complexes for sections on opens
and higher direct images.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : CxSh (TopSite X)}

lemma Soft.qiso_intoRsections [ParacompactSpace X] [RegularSpace X] (ha : A.Soft)
    (hb : A.BoundedBelow) : A.intoRsections.Qiso :=
  ha.global_qiso A.flabby_god.soft hb hb.god (A.augment_qiso hb)

namespace Flabby

lemma qiso_intoRsections (ha : A.Flabby) (hb : A.BoundedBelow) : A.intoRsections.Qiso :=
  ha.global_qiso A.flabby_god hb hb.god (A.augment_qiso hb)

variable {U : Sh (TopSite X)}

lemma section_acyclic (ha : A.Flabby) (hb : A.BoundedBelow)
    (hu : ∀ x, Subsingleton (U x))
    (h : ∀ x, (A.stalk x).Acyclic) : (A.sectionCx U).Acyclic := by
  intro i
  refine Cx.exact_iff.mpr fun s hs => ?_
  obtain ⟨g,hg,e⟩ := (ha i).global_hom hu s
  have op : IsOpen {x | Nonempty (U x)} := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨a⟩
    obtain ⟨V,hx,t,-⟩ := U.sheets.exists_good a
    exact ⟨V,fun y hy => ⟨t y ⟨hy⟩⟩,V.isOpen,hx.down⟩
  obtain ⟨t,ht,ht'⟩ := ha.patchable.primitive .opens hb (fun x j _ => h x j)
    (sub_add_cancel i 1) op (hg.on _) (by
      rintro x ⟨a⟩
      rw [e x a]
      exact Cx.exact_iff.mp (h x _) _ (hs.map (A.sectionEval U x a)))
  exact ⟨A.mkSection (fun x _ => t x) (fun V _ _ => ht V),
    section_ext fun x a => (ht' x ⟨a⟩).trans (e x a)⟩

variable {B : CxSh (TopSite X)}

lemma section_qiso (ha : A.Flabby) (hb : B.Flabby)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow) (hu : ∀ x, Subsingleton (U x))
    {u : A.Hom B} (he : u.Qiso) :
    (u.onSection U).Qiso :=
  fiber.acyclic_section_iff.mp (section_acyclic (ha.patchable.fiber hb.patchable u)
    (ha'.fiber hb') hu fun x => Cx.fiber.acyclic_iff.mpr (he x))

lemma qiso_intoCochains (ha : A.Flabby) (hb : A.BoundedBelow)
    (U : Sh (TopSite X)) (hu : ∀ x, Subsingleton (U x)) : (A.intoCochains U).Qiso :=
  ha.section_qiso A.flabby_god hb hb.god hu (A.augment_qiso hb)

lemma push_qiso (ha : A.Flabby) (hb : B.Flabby)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (he : u.Qiso) (f : Geom (TopSite X) (TopSite Y)) :
    (u.push f).Qiso :=
  u.qiso_push f fun V =>
    ha.section_qiso (U := f.overSh V) hb ha' hb' (fun _ => inferInstance) he

lemma qiso_pushToR (ha : A.Flabby) (hb : A.BoundedBelow) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushToR A).Qiso :=
  ha.push_qiso A.flabby_god hb hb.god (A.augment_qiso hb) f

end Flabby

end OAI.NumberTheory.Transcendence.CxSh
