module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
public import OAI.NumberTheory.Langlands.BUP.UltraHom

/-!
# Uniqueness of a traced mark, pointwise

As for additivity (`TraceAdds`), assemble component
isomorphisms of targets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG _root_.Filter

section
variable {D : DGCat.{0}} {m m' : Mark D}

/-- Pointwise agreement up to post-isomorphism. -/
def Correspond (m m' : Mark D) : Prop :=
  ∀ x, ∃ i : m.obj x ≅ m'.obj x, m.arrow x ≫ i.hom = m'.arrow x

theorem correspond_of_iso (i : m.T ≅ m'.T) (h : m.s ≫ i.hom = m'.s) :
    m.Correspond m' := by
  intro x
  exact ⟨isoV i x, (atV_comp ..).symm.trans (congrArg (fun f => atV f x) h)⟩

private theorem slide {x y : D.Obj} (i : x ≅ y)
    (j : m.obj x ≅ m'.obj x) (e : m.arrow x ≫ j.hom = m'.arrow x) :
    ∃ k : m.obj y ≅ m'.obj y, m.arrow y ≫ k.hom = m'.arrow y := by
  refine ⟨m.h.mapIso i.symm ≪≫ j ≪≫ m'.h.mapIso i, ?_⟩
  change _ ≫ m.h.map i.inv ≫ j.hom ≫ m'.h.map i.hom = _
  rw [← m.naturality_assoc, ← Category.assoc (m.arrow x), e, ← m'.naturality,
    i.inv_hom_id_assoc]

private theorem transfer {x y z w : D.Obj} {f : x ⟶ y} {g : x ⟶ z} {h : x ⟶ w}
    {a : y ≅ w} {b : z ≅ w} (p : f ≫ a.hom = h) (q : g ≫ b.hom = h) :
    f ≫ a.hom ≫ b.inv = g := by
  rw [← Category.assoc, p, ← q, Category.assoc, b.hom_inv_id, Category.comp_id]

end

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {n n' : ∀ i, Mark (C i)} {m m' : Mark K.cat}

theorem Trace.of_correspond (t : Trace K n' m)
    (h : ∀ᶠ i in U.f, (n i).Correspond (n' i)) : Trace K n m := by
  intro x
  obtain ⟨y, f, a, b⟩ := t x
  refine ⟨y, f, a, ?_⟩
  filter_upwards [h, b] with i c ⟨j, e⟩
  obtain ⟨k, p⟩ := c (x.1 i)
  exact ⟨j ≪≫ k.symm, transfer e p⟩

theorem Trace.correspond (t : Trace K n m) (t' : Trace K n m') (v : K.Valid)
    (s : K.EventuallyExact (D := K.cat.triCat) K.q.h) : m.Correspond m' := by
  intro X
  obtain ⟨x, ⟨i⟩⟩ := v.exists_rep X
  obtain ⟨y, f, ⟨a, u⟩, h⟩ := t x
  obtain ⟨z, g, ⟨b, u'⟩, h'⟩ := t' x
  obtain ⟨k, r⟩ := K.assemble_hom (X := y) (Y := z)
    (p := fun i k => IsIso k ∧ (K.eval i).h.map f ≫ k = (K.eval i).h.map g) (by
      filter_upwards [h, h'] with i ⟨a, u⟩ ⟨b, u'⟩
      exact ⟨a.hom ≫ b.inv, inferInstance, transfer u u'⟩)
  have := s.map_isIso (f := k) (r.mono fun _ t => t.1)
  have e : K.q.h.map (f ≫ k) = K.q.h.map g :=
    s.map_eq (r.mono fun _ t => (Functor.map_comp ..).trans t.2)
  refine slide i (a.symm ≪≫ asIso (K.q.h.map k) ≪≫ b) ?_
  change _ ≫ a.inv ≫ K.q.h.map k ≫ b.hom = _
  rw [← u, Category.assoc, a.hom_inv_id_assoc,
    ← Category.assoc, ← K.q.h.map_comp, e, u']

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
