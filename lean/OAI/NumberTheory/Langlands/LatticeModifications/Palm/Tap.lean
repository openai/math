module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
public import OAI.NumberTheory.Langlands.BUP.Issue

/-!
# Moving an arrow property through trace

Used on the two sides of a rotor to isolate its summands.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory Limits DG Collapse _root_.Filter

variable {C : DGCat.{0}} (m : Mark C) {X Y : C.Obj}

/-- The mark factors through this arrow. -/
def Pass (f : X ⟶ Y) := ∃ g, f ≫ g = m.arrow X

/-- The mark annihilates this arrow. -/
def Drop (f : X ⟶ Y) := f ≫ m.arrow Y = 0


variable {X' Y' : C.Obj} {m} {f : X ⟶ Y} {f' : X' ⟶ Y'}

theorem Pass.of_iso (i : X ≅ X') (j : Y ≅ Y') (e : f ≫ j.hom = i.hom ≫ f')
    (h : Pass m f') : Pass m f := by
  obtain ⟨g,r⟩ := h
  refine ⟨j.hom ≫ g ≫ m.h.map i.inv, ?_⟩
  rw [← Category.assoc, e, Category.assoc, ← Category.assoc f', r,
    ← m.naturality, i.hom_inv_id_assoc]


theorem Drop.of_iso (i : X ≅ X') (j : Y ≅ Y') (e : f ≫ j.hom = i.hom ≫ f')
    (h : Drop m f') : Drop m f := by
  unfold Drop at *
  rw [← cancel_mono (m.h.map j.hom), zero_comp, Category.assoc, ← m.naturality,
    ← Category.assoc, e, Category.assoc, h, comp_zero]

open Graph.Rep

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {m : Mark K.cat} {n : ∀ i, Mark (C i)}
  (v : K.Valid) (w : K.Thin) (t : Mark.Trace K n m)
include v w t

theorem trace_pass {X Y : K.pre.Obj} (f : X ⟶ Y)
    (h : ∀ᶠ i in U.f, Pass (n i) ((K.eval i).h.map f)) : Pass m (K.q.h.map f) := by
  obtain ⟨Z,g,⟨j,a⟩,b⟩ := t X
  obtain ⟨k,l⟩ := K.assemble_hom (X := Y) (Y := Z)
    (p := fun i k => (K.eval i).h.map f ≫ k = (K.eval i).h.map g)
    ((h.and b).mono fun i ⟨⟨p,q⟩,e,r⟩ => ⟨p ≫ e.inv, by
      erw [← Category.assoc, q, ← r, Category.assoc, e.hom_inv_id, Category.comp_id]⟩)
  refine ⟨K.q.h.map k ≫ j.hom, ?_⟩
  erw [← Category.assoc, ← Functor.map_comp, ← a]
  exact congrArg (· ≫ _) ((v.evExact w).map_eq
    (l.mono fun _ e => (Functor.map_comp ..).trans e))

theorem trace_drop {X Y : K.pre.Obj} (f : X ⟶ Y)
    (h : ∀ᶠ i in U.f, Drop (n i) ((K.eval i).h.map f)) : Drop m (K.q.h.map f) := by
  obtain ⟨Z,g,⟨j,a⟩,b⟩ := t Y
  have z : K.q.h.map (f ≫ g) = 0 := by
    rw [← K.q.h.map_zero X Z]
    apply (v.evExact w).map_eq
    filter_upwards [h,b] with i d ⟨e,r⟩
    erw [Functor.map_zero, ← cancel_mono e.hom, zero_comp, Functor.map_comp, Category.assoc, r]
    exact d
  unfold Drop
  erw [← a, ← Category.assoc, ← Functor.map_comp, z, zero_comp]

variable {G : Graph} {x : ∀ i, G.Rep (C i).Obj} {X : G.Rep K.cat.Obj}
  (q : K.Issues x X) {a b : G.Obj} (f : G.edge a b)
include q

theorem issue_pass (h : ∀ᶠ i in U.f, Pass (n i) ((x i).map f)) : Pass m (X.map f) := by
  obtain ⟨y,c,⟨j⟩⟩ := q
  apply Pass.of_iso (isoAt j.symm _) (isoAt j.symm _) (j.inv.naturality f)
  exact trace_pass v w t _ (h.mono fun i p =>
    Pass.of_iso (isoAt (c i).some _) (isoAt (c i).some _) ((c i).some.hom.naturality f) p)

theorem issue_drop (h : ∀ᶠ i in U.f, Drop (n i) ((x i).map f)) : Drop m (X.map f) := by
  obtain ⟨y,c,⟨j⟩⟩ := q
  apply Drop.of_iso (isoAt j.symm _) (isoAt j.symm _) (j.inv.naturality f)
  exact trace_drop v w t _ (h.mono fun i p =>
    Drop.of_iso (isoAt (c i).some _) (isoAt (c i).some _) ((c i).some.hom.naturality f) p)

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
