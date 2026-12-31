module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Lifting enhanced sections through a bounded ultraproduct

This supplements `LiftMark`. We *keep* the enhanced equalities
used to construct the bridge, rather than retaining only their pointwise
consequences. Also we lift a section against prescribed target
isomorphisms. In particular, an endomorphism of the identity lifts as an
endomorphism of the identity through the canonical unit identifications.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false -- for performance

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)

abbrev rowIso (i : I) (F : Enh K.pre K.pre) (H : Enh (C i) (C i)) :=
  ((K.eval i).post _).h.obj F ≅ ((K.eval i).enh.pre _).h.obj H

abbrev quotientIso (F : Enh K.pre K.pre) (G : Enh K.cat K.cat) :=
  (K.q.post _).h.obj F ≅ (K.q.pre _).h.obj G

def rowUnit (i : I) : rowIso K i K.pre.eta (C i).eta :=
  eqToIso (by
    change ((K.eval i).post _).obj K.pre.eta = (C i).eta.comp (K.eval i).enh
    rw [DGCat.Obj.eta_comp, ← Strict.enh_comp, DGCat.Obj.comp_eta])

def quotientUnit : quotientIso K K.pre.eta K.cat.eta :=
  eqToIso (by
    change K.q.comp K.pre.eta = K.cat.eta.comp K.q
    rw [DGCat.Obj.eta_comp, DGCat.Obj.comp_eta])

/-- Enhanced compatibility along both legs of
`(component i) ← prequotient → quotient`. -/
def Glides (n : ∀ i, Mark (C i))
    {F : Enh K.pre K.pre} {G : Enh K.cat K.cat}
    (t : K.pre.eta ⟶ F) (u : K.cat.eta ⟶ G)
    (r : ∀ i, rowIso K i F (n i).T) (q : quotientIso K F G) : Prop :=
  (∀ i, ((K.eval i).post _).h.map t ≫ (r i).hom =
        (rowUnit K i).hom ≫ ((K.eval i).enh.pre _).h.map (n i).s) ∧
  (K.q.post _).h.map t ≫ q.hom =
    (quotientUnit K).hom ≫ (K.q.pre _).h.map u

/-- Enhanced compatibility of marks (via some target isomorphisms). -/
def Gathers (n : ∀ i, Mark (C i)) (m : Mark K.cat) : Prop :=
  ∃ p : Mark K.pre, ∃ r q, Glides K n p.s m.s r q

/-- Enhanced endomorphism of the identity functor. -/
abbrev EndId (D : DGCat.{0}) := D.eta ⟶ D.eta

abbrev centralMark {D : DGCat.{0}} (s : EndId D) : Mark D :=
  ⟨D.eta, s⟩

/-- Enhanced compatibility of endomorphisms of the identity
(via the canonical unit identifications). -/
def Radiates (s : ∀ i, EndId (C i)) (u : EndId K.cat) : Prop :=
  ∃ t : EndId K.pre, Glides K (fun i => centralMark (s i))
    t u (rowUnit K) (quotientUnit K)

variable {K} {n : ∀ i, Mark (C i)}

theorem exists_glides (v : K.Valid) (F : Enh K.pre K.pre) (G : Enh K.cat K.cat)
    (r : ∀ i, rowIso K i F (n i).T) (q : quotientIso K F G) :
    ∃ t u, Glides K n t u r q := by
  obtain ⟨t, ht⟩ := K.hom_exists (f := K.pre.eta) (g := F) (fun i =>
    ((rowUnit K i).hom ≫ ((K.eval i).enh.pre _).h.map (n i).s) ≫ (r i).inv)
  let := v.verdier.full K.cat
  obtain ⟨u, hu⟩ := (K.q.pre _).h.map_surjective (X := K.cat.eta) (Y := G)
    ((quotientUnit K).inv ≫ (K.q.post _).h.map t ≫ q.hom)
  refine ⟨t, u, fun i => ?_, ?_⟩
  · exact ((Iso.comp_inv_eq (r i)).mp (ht i).symm).symm
  · exact (Iso.inv_comp_eq _).mp hu.symm

theorem exists_radiates (v : K.Valid) (s : ∀ i, EndId (C i)) :
    ∃ u, Radiates K s u := by
  obtain ⟨t, u, h⟩ := exists_glides (n := fun i => centralMark (s i)) v _ _
    (rowUnit K) (quotientUnit K)
  exact ⟨u, t, h⟩

theorem via_gathers (v : K.Valid) (G : Enh K.cat K.cat)
    (h : K.Via K id (fun i => DMap.mk (n i).T) (DMap.mk G)) :
    ∃ u, Gathers K n ⟨G, u⟩ := by
  obtain ⟨f, a, b⟩ := h
  induction f using DMap.ind with | _ F =>
  simp only [BUP.small, Strict.arr, ← DMap.mk_comp, Strict.enh_comp, DMap.mk_eq] at a
  rw [BUP.promote, ← DMap.mk_comp, ← DMap.mk_comp, DMap.mk_eq] at b
  obtain ⟨t, u, h⟩ := exists_glides (n := n) v F G (fun i => (a i).some) b.some
  exact ⟨u, ⟨F, t⟩, _, _, h⟩

theorem exists_gathers (v : K.Valid)
    (adm : K.Admits K id (fun i => DMap.mk (n i).T)) :
    ∃ m, Gathers K n m := by
  have a := adm.via v v
  rw [← DMap.mk_rep (K.send ..)] at a
  obtain ⟨_, h⟩ := via_gathers v _ a
  exact ⟨_, h⟩

private theorem atV_eqToIso {D : DGCat.{0}} {S : Shape} {f g : Diag S D}
    (e : f = g) (x) : atV (eqToIso e).hom x = eqToHom (by rw [e]) := by
  cases e
  exact atV_id _ _

theorem Gathers.trace {m} (h : Gathers K n m) : Trace K n m := by
  obtain ⟨p, r, q, a, b⟩ := h
  intro x
  refine ⟨_, p.arrow x, ⟨isoV q x, ?_⟩, .of_forall (fun i => ⟨isoV (r i) x, ?_⟩)⟩
  · have e := congrArg (fun f => atV f x) b
    rw [atV_comp, atV_post_enh, atV_comp, quotientUnit, atV_eqToIso, atV_pre] at e
    exact e.trans (Category.id_comp _)
  · have e := congrArg (fun f => atV f x) (a i)
    rw [atV_comp, atV_post, atV_comp, rowUnit, atV_eqToIso, atV_pre] at e
    exact e.trans (Category.id_comp _)

theorem Radiates.gathers {s u} (h : Radiates K s u) :
    Gathers K (fun i => centralMark (s i)) (centralMark u) := by
  obtain ⟨t, a⟩ := h
  exact ⟨centralMark t, _, _, a⟩

/-- Literal reading (not just up to post-isomorphism) on any
representative x. -/
theorem Radiates.read {s u} (h : Radiates K s u) (x : K.pre.Obj) :
    ∃ f : x ⟶ x,
      (∀ i, (K.eval i).h.map f = atV (s i) (x.1 i)) ∧
      K.q.h.map f = atV u (K.ob x) := by
  obtain ⟨t, a, b⟩ := h
  refine ⟨atV t x, fun i => ?_, ?_⟩
  · have e := congrArg (fun f => atV f x) (a i)
    rw [atV_comp, atV_post, atV_comp, rowUnit, atV_eqToIso, atV_pre] at e
    exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
  · have e := congrArg (fun f => atV f x) b
    rw [atV_comp, atV_post_enh, atV_comp, quotientUnit, atV_eqToIso, atV_pre] at e
    exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
