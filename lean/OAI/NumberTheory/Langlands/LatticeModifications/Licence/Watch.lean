module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.Price.Display

/-! # Pinning tester evaluation on a canonical licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι]
variable {S : Test ι} {G : Graph}
variable {C : DGCat.{0}} [Stable C]

/-- A tester evaluation. Display and positive identification on generators. -/
structure Watch (d : ι → ℕ) (M : Metal)
    (R : Roll G S.Packet M.C.Obj)
    (p : (ι → ℂ) → Price C.triCat)
    (g : G.Rep C.Obj) where
  view : C ⟶ S.Rep M.C
  display {Q} : Charter d S M Q → ∀ ⦃z⦄, z ∈ Probe.upper →
    (p z).Display (Q z) view.h
  frame : R.Frame ((g.post view.h).post (S.observe M.C))

variable {d : ι → ℕ} {M : Metal} {R : Roll G S.Packet M.C.Obj} {m : Seal.Mode}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}

namespace Watch

variable (w : Watch d M R p g)

/-- Evaluation on a packet. -/
abbrev seen (x : S.Packet) : C.Obj ⥤ M.C.Obj :=
  w.view.h ⋙ S.observe M.C ⋙ (evaluation _ _).obj x

/-- Positive identification. -/
abbrev iso (i x) (h : R.live i x) :
    (w.seen x).obj (g.obj i) ≅ R.obj i x :=
  (w.frame.vertex i).iso x h

/-- Restrict at the generating graph. -/
def pre {H} (j : Graph.Map H G) : Watch d M (R.pre j) p (g.pre j) :=
  ⟨w.view,w.display,w.frame.pre j⟩

theorem reads : Reads S G M R (g.post w.view.h) := ⟨w.frame⟩

end Watch

theorem Charter.complete {Q} (c : Charter d S M Q) (z) : (Q z).Complete :=
  (c.model c.lines.choose_spec).complete z

theorem Charter.eq {Q Q'} (c : Charter d S M Q) (c' : Charter d S M Q') :
    Set.EqOn Q Q' Probe.upper :=
  c.unique c.lines.choose_spec (c'.model c.lines.choose_spec).toView

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

/-- Any witness to `Canonical` yields a Watch with that very evaluation. -/
theorem watch_of_seal {Q} (c : Charter d S M Q) {a} (r : Reads S G M R a)
    (s : Seal (base S G M Q a)) (t : s.Spec m)
    (e : C ≅ s.S) (f : ∀ z, (p z.val).Display (s.price z) e.hom.h)
    (j : g.post e.hom.h ≅ s.gen.sketch) :
    ∃ w : Watch d M R p g, w.view = e.hom ≫ DMap.mk s.test := by
  let i := e.hom.hComp (DMap.mk s.test) ≪≫
    Functor.isoWhiskerLeft _ (isoH (DMap.mkRepIso _))
  have u := t.agreement
  change Nonempty (s.test.comp s.gen ≅ a.diag) at u
  rw [sketch_iso, s.test.sketch_comp, Graph.Rep.sketch_diag] at u
  let b := g.postIso i ≪≫ Graph.Rep.isoPost j s.test.h ≪≫ u.some
  refine ⟨⟨_,?_,r.some.ofIso (Graph.Rep.isoPost b _)⟩,rfl⟩
  intro Q' c' z h
  rw [c'.eq c h]
  exact ((f ⟨_,h⟩).trans (t.display _)).of_iso i.symm


theorem Canonical.watch (k : Canonical d S G M R m C p g) :
    Nonempty (Watch d M R p g) := by
  obtain ⟨_,_,c,_,r,_,s,t,_,e,f,⟨j⟩⟩ := k
  exact ⟨(watch_of_seal c r s t e f j).choose⟩

/-- Thus a Watch always has exactly the evaluation in the licence. -/
theorem Canonical.view (k : Canonical d S G M R m C p g)
    (w u : Watch d M R p g) : w.view = u.view := by
  obtain ⟨_,Q,c,a,_,r,s,t,_,e,f,⟨j⟩⟩ := k
  let i := inv e.hom
  let l : s.gen.sketch.post i.h ≅ g :=
    Graph.Rep.isoPost j.symm _ ≪≫ g.postIso (DMap.hUnit e.hom).symm
  have h (v : Watch d M R p g) z : (i ≫ v.view).Shows (s.price z) (Q z.val) (1*1) := by
    refine DMap.Shows.trans ?_ (DMap.shows_one.mpr (v.display c z.2))
    refine DMap.shows_of_trans (DMap.shows_one.mpr (f z)) ?_
    rw [IsIso.inv_hom_id,one_mul]
    exact .refl _
  have x (v : Watch d M R p g) :
      Nonempty (((i ≫ v.view).rep.comp s.gen) ≅ a.diag) := by
    rw [sketch_iso,DGCat.Obj.sketch_comp,Graph.Rep.sketch_diag]
    exact ⟨s.gen.sketch.postIso (i.hComp v.view) ≪≫
      Graph.Rep.isoPost l v.view.h ≪≫ (r _ v.reads).some.symm⟩
  obtain ⟨b,_⟩ := t.iso (fun _ => m.complete (c.complete _))
    (h w) (h u) ((x w).some ≪≫ (x u).some.symm)
  apply (cancel_epi i).mp
  exact (DMap.mk_rep _).symm.trans ((DMap.mk_eq.mpr ⟨b⟩).trans (DMap.mk_rep _))

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
