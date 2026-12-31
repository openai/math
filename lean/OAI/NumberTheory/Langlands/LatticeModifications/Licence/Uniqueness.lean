module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
import OAI.NumberTheory.Langlands.Show

/-! # Extending enhanced isomorphisms from generators -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence
open _root_.CategoryTheory DG Pair.Illum Gear

variable {A B C : DGCat.{0}} {G : Graph}

/-- Isomorphisms of the generator restrictions extend enhancedly. -/
def Joins (g : G.Rep A.Obj) (x y : Gear A C) :=
  ∀ a : g.post x.h ≅ g.post y.h,
    ∃ i, x.Gel y i ∧ g.postIso i = a

variable {g : G.Rep A.Obj} {x y : Gear A C}

theorem Joins.replace {k} (j : g ≅ k) (h : Joins k x y) : Joins g x y := by
  intro a
  let u := Graph.Rep.isoPost j x.h
  let v := Graph.Rep.isoPost j y.h
  obtain ⟨i,b,r⟩ := h (u.symm ≪≫ a ≪≫ v)
  refine ⟨i,b,?_⟩
  have w : g.postIso i ≪≫ v = u ≪≫ k.postIso i :=
    Iso.ext (Graph.Rep.Hom.ext (funext fun _ => (i.hom.naturality _).symm))
  rw [r, Iso.self_symm_id_assoc] at w
  exact Iso.ext ((cancel_mono v.hom).mp (congrArg (·.hom) w))

theorem Joins.pull [Gels] (p : Gear A B) {x y : Gear B C}
    (h : Joins (g.post p.h) x y) :
    Joins g (p.seq x) (p.seq y) := by
  intro a
  obtain ⟨i,b,r⟩ := h a
  exact ⟨_, b.pre p, r⟩

theorem Joins.of_code [Gels] {x' y' : Gear A C}
    (u : x'.code = x.code) (v : y'.code = y.code) (h : Joins g x y) :
    Joins g x' y' := by
  intro a
  obtain ⟨i,b⟩ := Gels.code.mp u
  obtain ⟨j,c⟩ := Gels.code.mp v
  obtain ⟨k,d,r⟩ := h ((g.postIso i).symm ≪≫ a ≪≫ g.postIso j)
  refine ⟨_, b.trans (d.trans c.symm), ?_⟩
  change g.postIso i ≪≫ g.postIso k ≪≫ (g.postIso j).symm = a
  rw [r]
  simp only [Iso.trans_assoc,Iso.self_symm_id_assoc,Iso.self_symm_id,Iso.trans_refl]

variable {ι : Type} [Fintype ι] {S : Test ι} {M : Metal}
    {d : ι → ℕ} {R : Roll G S.Packet M.C.Obj} {m : Seal.Mode}
    [Stable A] {p : (ι → ℂ) → Price A.triCat}

theorem Canonical.joins [Gels] (k : Canonical d S G M R m A p g)
    (x y : Watch d M R p g) :
    Joins g (ofMap x.view) (ofMap y.view) := by
  obtain ⟨_,Q,c,_,_,_,s,t,_,e,f,⟨j⟩⟩ := k
  let n := inv e.hom
  have h (v : Watch d M R p g) z : (n ≫ v.view).Shows (s.price z) (Q z.val) (1*1) := by
    refine DMap.Shows.trans ?_ (DMap.shows_one.mpr (v.display c z.2))
    refine DMap.shows_of_trans (DMap.shows_one.mpr (f z)) ?_
    rw [IsIso.inv_hom_id,one_mul]
    exact .refl _
  have b (v : A ⟶ S.Rep M.C) : (ofMap v).code = ((ofMap e.hom).seq (ofMap (n ≫ v))).code := by
    rw [seq_code,ofMap_code,ofMap_code,ofMap_code,IsIso.hom_inv_id_assoc]
  let F := n ≫ x.view
  let H := n ≫ y.view
  refine .of_code (b _) (b _) (.pull _ (.replace j ?_))
  intro i
  obtain ⟨α,r⟩ := G.full_iso (X := F.rep.comp s.gen) (Y := H.rep.comp s.gen)
    (Graph.Rep.isoAt i) (fun e => by
      rw [DGCat.Obj.comp_arm,DGCat.Obj.comp_arm]
      exact i.hom.naturality e)
  obtain ⟨l,w⟩ := t.iso (fun _ => m.complete (c.complete _)) (h x) (h y) α
  refine ⟨isoH l,⟨l,?_⟩,?_⟩
  · change Iso.refl _ ≪≫ _ ≪≫ Iso.refl _ = _
    erw [Iso.refl_trans,Iso.trans_refl]
  · refine Iso.ext (Graph.Rep.Hom.ext (funext fun v =>
      (atV_pre s.gen l.hom v).symm.trans ((congrArg (atV · v) w).trans (r v))))

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
