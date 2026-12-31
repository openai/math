module

public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
public import OAI.NumberTheory.Langlands.ClosureHom.Res
public import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# A setting for arithmetic class formations

We use a class of fields (number fields, local fields) and extensions,
essentially closed under all finite extensions.
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.WeilAtlas

open Langlands

structure Site where
  Obj : Type 1
  carrier : Obj → Type
  [field (X : Obj) : Field (carrier X)]
  [perfect (X : Obj) : PerfectField (carrier X)]
  [sc (X : Obj) : SecondCountableTopology (AbsGal (carrier X))]
  good {K L : Obj} : (carrier K →+* carrier L) → Prop
  id (K : Obj) : good (RingHom.id (carrier K))
  comp_iff {K L M : Obj} {f : carrier K →+* carrier L} (g : carrier L →+* carrier M) :
    good f → (good (g.comp f) ↔ good g)
  finite {K L : Obj} {f : carrier K →+* carrier L} : good f → f.Finite
  open_extension (K : Obj) (H : Subgroup (AbsGal (carrier K))) :
    IsOpen (H : Set (AbsGal (carrier K))) →
    ∃ L : Obj, ∃ f : ClosureHom (carrier K) (carrier L), good f.base ∧ f.range = H

attribute [instance] Site.field Site.perfect Site.sc

variable {S : Site}

instance : CoeSort S.Obj Type := ⟨S.carrier⟩

/-- Admissible closure hom. -/
structure Arrow (K L : S.Obj) extends ClosureHom K L where
  good : S.good base

/-- Galois arrow. -/
structure GArrow (K L : S.Obj) extends Arrow K L where
  gal : base.IsGalois

variable {K L M N : S.Obj}

theorem Arrow.ext {f g : Arrow K L} (h : f.toClosureHom = g.toClosureHom) : f = g := by
  cases f; cases g; congr

theorem GArrow.ext {f g : GArrow K L} (h : f.toArrow = g.toArrow) : f = g := by
  cases f; cases g; congr

namespace Arrow

@[expose] def id (K : S.Obj) : Arrow K K :=
  ⟨.id K, S.id K⟩

@[expose] def comp (g : Arrow L M) (f : Arrow K L) : Arrow K M :=
  ⟨g.toClosureHom.comp f.toClosureHom, (S.comp_iff _ f.good).mpr g.good⟩

variable (f : Arrow K L)

theorem assoc (g : Arrow L M) (a : Arrow M N) :
    (a.comp g).comp f = a.comp (g.comp f) :=
  ext (ClosureHom.comp_assoc ..)

@[simp] theorem comp_id : f.comp (.id K) = f := ext (ClosureHom.comp_id _)
@[simp] theorem id_comp : (id L).comp f = f := ext (ClosureHom.id_comp _)

theorem fin : f.base.Finite := S.finite f.good

instance : Finite f.base.Gal := f.fin.gal

theorem op : IsOpen (f.range : Set (AbsGal K)) := f.isOpen_range f.fin

theorem cancel {g g' : Arrow L M} (h : g.comp f = g'.comp f) : g = g' :=
  ext (f.comp_right_cancel f.fin (congrArg toClosureHom h))

theorem covers (g : Arrow L M) : (g.comp f).range ≤ f.range :=
  f.range_comp_le _

theorem factors (a : Arrow K M) (ha : a.range ≤ f.range) :
    ∃ g : Arrow L M, g.comp f = a := by
  obtain ⟨g, h⟩ := f.exists_factor f.fin a.toClosureHom ha
  have : g.base.comp f.base = a.base := congrArg ClosureHom.base h
  exact ⟨⟨g, (S.comp_iff _ f.good).mp (this.symm ▸ a.good)⟩, ext h⟩

theorem exists_arrow (K : S.Obj) (H : Subgroup (AbsGal K)) (h : IsOpen (H : Set (AbsGal K))) :
    ∃ L, ∃ f : Arrow K L, f.range = H := by
  obtain ⟨L, f, hf, he⟩ := S.open_extension K H h
  exact ⟨L, ⟨f, hf⟩, he⟩

end Arrow

variable (f : GArrow K L)

@[expose] def GArrow.q : AbsGal K →* f.base.Gal := f.res f.fin f.gal

theorem GArrow.ker : f.q.ker = f.range := f.ker_res f.fin f.gal

theorem GArrow.one_iff (x) : f.q x = 1 ↔ x ∈ f.range := by rw [← f.ker]; rfl

theorem GArrow.onto : Function.Surjective f.q := f.surjective_res f.fin f.gal

theorem GArrow.card : Nat.card f.base.Gal = f.base.degree := f.gal.card_gal f.fin

theorem GArrow.pos : 0 < f.base.degree := f.card ▸ Nat.card_pos

/-- Triangle: cut the Galois extension f at the subextension a. -/
structure Cut (a : Arrow K M) (b : GArrow M L) : Prop where
  eq : b.comp a = f.toArrow

theorem GArrow.gal_right {a : Arrow K M} {b : Arrow M L} (h : b.comp a = f.toArrow) :
    b.base.IsGalois := by
  rw [← b.normal_range_iff b.fin]
  have : (b.comp a).range.Normal := by rw [h, ← f.ker]; infer_instance
  have h' : (b.comp a).range = b.range.map a.galMap.toMonoidHom := a.range_comp _
  rw [h'] at this
  rw [← b.range.comap_map_eq_self_of_injective (f := a.galMap.toMonoidHom)
    (a.injective_galMap a.fin)]
  exact this.comap _

theorem GArrow.exists_cut (a : Arrow K M) (h : f.range ≤ a.range) : ∃ b, Cut f a b := by
  obtain ⟨b, hb⟩ := a.factors f.toArrow h
  exact ⟨⟨b, f.gal_right hb⟩, ⟨hb⟩⟩

namespace Cut

variable {f} {a : Arrow K M} {b : GArrow M L} (d : Cut f a b)

include d

theorem unique {b' : GArrow M L} (d' : Cut f a b') : b = b' :=
  GArrow.ext (a.cancel (d.eq.trans d'.eq.symm))

theorem le : f.range ≤ a.range := by rw [← d.eq]; exact a.covers _

theorem map_range : b.range.map a.galMap.toMonoidHom = f.range := by
  rw [← d.eq]; exact (a.range_comp _).symm

theorem degree : f.base.degree = b.base.degree * a.base.degree := by
  rw [← f.index_range f.fin, ← b.index_range b.fin, ← a.index_range a.fin, ← d.map_range]
  exact b.range.index_map_of_injective (a.injective_galMap a.fin)

theorem base : b.base.comp a.base = f.base := congrArg (fun i => i.base) d.eq

theorem sq : (RingHom.id L).comp f.base = b.base.comp a.base := d.base.symm

@[expose] def sub : b.base.Gal →* f.base.Gal :=
  f.gal.restrict b.base a.base (.id _) d.sq

theorem inj : Function.Injective d.sub :=
  f.gal.restrict_injective _ _ _ _ (fun x => ⟨x, rfl⟩)

theorem sub_apply (g) (x) : d.sub g x = g x :=
  f.gal.map_restrict _ _ _ d.sq g x

theorem sub_q (x) : d.sub (b.q x) = f.q (a.galMap x) :=
  (f.res_galMap f.fin f.gal b.toClosureHom b.fin b.gal a.toClosureHom (.id _)
    (by rw [ClosureHom.id_comp]; exact congrArg Arrow.toClosureHom d.eq.symm) x).symm

end Cut

theorem Cut.mem_sub {f} {a : Arrow K M} {b : GArrow M L} (d : Cut f a b)
    (x) : f.q x ∈ d.sub.range ↔ x ∈ a.range := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨y, rfl⟩ := b.onto g
    have : x / a.galMap y ∈ f.range := by
      rw [← f.one_iff, map_div, ← d.sub_q, hg, div_self']
    simpa using a.range.mul_mem (d.le this) (show a.galMap y ∈ a.range from ⟨_, rfl⟩)
  · rintro ⟨y, rfl⟩
    exact ⟨_, d.sub_q y⟩

/-- Admissible fixed fields. -/
theorem GArrow.fixed (H : Subgroup f.base.Gal) :
    ∃ (M : S.Obj) (a : Arrow K M) (b : GArrow M L) (d : Cut f a b), d.sub.range = H := by
  have le : f.range ≤ H.comap f.q := by
    intro x hx
    change f.q x ∈ H
    rw [(f.one_iff _).mpr hx]
    exact H.one_mem
  obtain ⟨M, a, ha⟩ := Arrow.exists_arrow K (H.comap f.q)
    (Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (f.op.mem_nhds f.range.one_mem) le))
  obtain ⟨b, d⟩ := f.exists_cut a (ha.symm ▸ le)
  refine ⟨M, a, b, d, ?_⟩
  ext g
  obtain ⟨x, rfl⟩ := f.onto g
  rw [d.mem_sub, ha]
  rfl

namespace Cut

variable {f} {a : GArrow K M} {b : GArrow M L} (d : Cut f a.toArrow b)

include d

theorem sq' : b.base.comp a.base = f.base.comp (.id _) := d.base

@[expose] def down : f.base.Gal →* a.base.Gal :=
  a.gal.restrict f.base (.id _) b.base d.sq'

theorem down_q (x) : d.down (f.q x) = a.q x := by
  have h := a.res_galMap a.fin a.gal f.toClosureHom f.fin f.gal (.id _) b.toClosureHom
    (by rw [ClosureHom.comp_id]; exact congrArg Arrow.toClosureHom d.eq) x
  simpa using! h.symm

theorem down_onto : Function.Surjective d.down := by
  intro g
  obtain ⟨x, rfl⟩ := a.onto g
  exact ⟨_, d.down_q _⟩

theorem exact_down : d.sub.range = d.down.ker := by
  ext g
  obtain ⟨x, rfl⟩ := f.onto g
  rw [d.mem_sub, MonoidHom.mem_ker, d.down_q, a.one_iff]

@[expose] def kerMap : b.base.Gal →* d.down.ker :=
  d.sub.codRestrict _ (fun g => by rw [← d.exact_down]; exact ⟨_, rfl⟩)

theorem kerMap_bij : Function.Bijective d.kerMap := by
  refine ⟨fun _ _ h => d.inj (congrArg Subtype.val h), fun g => ?_⟩
  obtain ⟨x, hx⟩ := (show g.val ∈ d.sub.range from d.exact_down.symm ▸ g.prop)
  exact ⟨_, Subtype.ext hx⟩

theorem ker_card : Nat.card d.down.ker = b.base.degree := by
  rw [← b.card, Nat.card_congr (.ofBijective _ d.kerMap_bij)]

end Cut

end OAI.NumberTheory.Langlands.WeilAtlas
