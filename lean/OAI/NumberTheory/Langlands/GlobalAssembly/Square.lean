module

public import OAI.NumberTheory.Langlands.GlobalLocalization
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.TraceNormProperties
import OAI.NumberTheory.Langlands.PlacesMackey

/-!
# Local-global squares
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open LocalWeil Topology

structure Spot (F : Type) [Field F] [NumberField F] where
  v : Place F
  loc : ClosureHom F v.Comp
  base : loc.base = algebraMap F v.Comp

variable {F E M : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field M] [NumberField M]

variable (a : Spot F)

abbrev Spot.W := LocalWeil a.v.Comp
abbrev Spot.gal := a.loc.galMap.comp (toGalois _)
abbrev Spot.cl := (IdeleClass.single a.v).comp (classArith _)

theorem Spot.dense : DenseRange a.loc.base := a.base.symm ▸ a.v.denseRange

structure Square (b : Spot E) (f : ClosureHom F E) where
  g : ClosureHom a.v.Comp b.v.Comp
  cont : Continuous g.base
  eq : g.comp a.loc = b.loc.comp f

variable {a} {b : Spot E} {f : ClosureHom F E}
  (s : Square a b f)

abbrev Square.incl := map s.g s.cont

private theorem Square.rep : f.IsLocRep a.loc b.loc s.g 1 := fun x =>
  congrArg (fun j => j.bar x) s.eq

theorem Square.mem (x) : a.gal x ∈ f.range ↔ x ∈ Set.range s.incl := by
  change _ ↔ x ∈ s.incl.toMonoidHom.range
  rw [range_map]
  simpa using s.rep.mem_range_iff a.dense b.dense s.cont (toGalois _ x)

@[expose] def Square.comp {c : Spot M} {h : ClosureHom E M} (t : Square b c h)
    (r : Square a b f) : Square a c (h.comp f) :=
  ⟨t.g.comp r.g,t.cont.comp r.cont,by
    rw [ClosureHom.comp_assoc,r.eq,← ClosureHom.comp_assoc,t.eq]
    rfl⟩

private theorem Spot.ofLocal (c : Spot E) : Place.ofLocal c.loc.base = c.v := by
  rw [c.base]; exact c.v.ofLocal_comp

include s in
private theorem Square.place : f.locPlace a.loc 1 = b.v :=
  (s.rep.locPlace s.cont).trans b.ofLocal

include s in
theorem Square.over : b.v.restrict f.base = a.v := by
  rw [← s.place,f.restrict_locPlace,a.ofLocal]

theorem Square.base : s.g.base = Place.map f.base s.over := by
  have sq := congrArg ClosureHom.base s.eq
  rw [ClosureHom.comp_base,ClosureHom.comp_base,a.base,b.base] at sq
  refine DFunLike.coe_injective (a.v.denseRange.equalizer s.cont
    (Place.isometry_map _ _).continuous (funext fun x => ?_))
  exact (DFunLike.congr_fun sq x).trans (Place.map_algebraMap ..).symm

theorem Spot.extend (a : Spot F) (f : ClosureHom F E) :
    ∃ b, Nonempty (Square a b f) := by
  let w := f.locPlace a.loc 1
  have over : w.restrict f.base = a.v := (f.restrict_locPlace ..).trans a.ofLocal
  let g := ClosureHom.of (Place.map f.base over)
  have c : Continuous g.base := (Place.isometry_map _ _).continuous
  obtain ⟨r,hr⟩ := ClosureHom.exists_auto (g.comp a.loc) (w.loc.comp f)
    (by rw [ClosureHom.comp_base,a.base]; exact RingHom.ext (Place.map_algebraMap _ _))
  have rep : f.IsLocRep a.loc w.loc g r := fun x => congrArg (fun i => i.bar x) hr
  obtain ⟨t,σ,h⟩ := (f.locPlace_eq_iff a.loc a.dense).mp
    (show w = f.locPlace a.loc r from ((rep.locPlace c).trans w.ofLocal_comp).symm)
  rw [mul_one] at h
  refine ⟨⟨w,w.loc.comp (.auto σ),rfl⟩,⟨⟨g.comp (.auto t),c,?_⟩⟩⟩
  change _ = (w.loc.comp _).comp f
  rw [ClosureHom.comp_assoc,a.loc.auto_comp,h,← ClosureHom.comp_assoc,ClosureHom.auto_mul,
    ← ClosureHom.comp_assoc,hr,ClosureHom.comp_assoc,← f.auto_comp]
  rfl

theorem Spot.under (b : Spot E) (f : ClosureHom F E) :
    ∃ a, Nonempty (Square a b f) := by
  let v := b.v.restrict f.base
  let g : ClosureHom v.Comp b.v.Comp := ClosureHom.of (Place.map f.base rfl)
  obtain ⟨r,hr⟩ := ClosureHom.exists_auto (g.comp v.loc) (b.loc.comp f)
    (by rw [ClosureHom.comp_base b.loc,b.base]; exact RingHom.ext (Place.map_algebraMap _ _))
  exact ⟨⟨v,v.loc.comp (.auto r),rfl⟩,⟨⟨g,(Place.isometry_map _ _).continuous,hr⟩⟩⟩

theorem Square.independent [LocalReciprocity] {d : Spot E} (t : Square a d f) {x y}
    (e : s.incl x = t.incl y) :
    b.cl x = d.cl y := by
  obtain ⟨v,i,hi⟩ := d
  have vp : b.v = v := s.place.symm.trans t.place
  subst v
  obtain ⟨r,hr⟩ := s.g.exists_auto t.g (s.base.trans t.base.symm)
  obtain ⟨z,hz⟩ := b.loc.exists_auto i (b.base.trans hi.symm)
  have h : a.loc.galMap r = f.galMap z := by
    apply ClosureHom.auto_injective
    apply (s.g.comp a.loc).comp_left_cancel
    conv => rhs; rw [s.eq, ClosureHom.comp_assoc, ← f.auto_comp,
      ← ClosureHom.comp_assoc,hz]
    rw [ClosureHom.comp_assoc, ← a.loc.auto_comp, ← ClosureHom.comp_assoc,hr]
    exact t.eq
  have ri := s.rep.mem_range_iff a.dense b.dense s.cont r
  rw [inv_one,one_mul,mul_one,h] at ri
  obtain ⟨u,rfl⟩ := ri.mp ⟨z,rfl⟩
  have hsq := (s.g.auto_comp u).trans hr
  have ey : x = map (.auto u) continuous_id y := by
    apply injective_map s.g s.cont
    erw [e,← map_comp_apply]
    unfold Square.incl
    congr 2
    exact hsq.symm
  rw [ey]
  change IdeleClass.single _ (classArith _ _) = IdeleClass.single b.v (classArith _ y)
  congr 1
  erw [LocalReciprocity.classArith_map]
  have m := LocalReciprocity.classArith_map (.id b.v.Comp) continuous_id y
  simpa using m.symm

/-- Copy with base field map definitionally normalized. -/
@[expose] def Square.core : ClosureHom a.v.Comp b.v.Comp :=
  ⟨Place.map _ s.over,s.g.bar,by rw [← s.base]; exact s.g.commutes⟩

theorem Square.core_eq : s.core = s.g := ClosureHom.ext rfl

theorem Square.norm [LocalReciprocity] (x) :
    a.cl (s.incl x) = IdeleClass.norm f.base (b.cl x) := by
  change IdeleClass.single _ (classArith _ (map _ _ x)) = IdeleClass.norm _ (IdeleClass.single _ _)
  rw [LocalReciprocity.classArith_map,s.base,IdeleClass.norm_single _ s.over]
  rfl

theorem Square.gal (x) : a.gal (s.incl x) = f.galMap (b.gal x) := by
  change a.loc.galMap (toGalois _ (map _ _ x)) = _
  rw [toGalois_map,← ClosureHom.comp_galMap_apply,s.eq,ClosureHom.comp_galMap_apply]
  rfl

theorem Square.incl_comp {c : Spot M} {h : ClosureHom E M} (t : Square b c h) (x) :
    (t.comp s).incl x = s.incl (t.incl x) := map_comp_apply _ _ _ _ _

end OAI.NumberTheory.Langlands.GlobalAssembly
