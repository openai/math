module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Reclaim

/-!
# Reclaiming a station with idle extra labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open PIT

section

variable {G H : Graph} {C : Type} [Category.{0} C]

def RestEdge (x : (G.box H).Rep C) : Prop :=
  ∀ a i (e : H.edge i i), x.map (.vertical a e) = 𝟙 _

lemma RestEdge.of_iso {x y : (G.box H).Rep C} (h : RestEdge y) (r : x ≅ y) : RestEdge x := by
  intro a i e
  rw [← cancel_mono (Graph.Rep.isoAt r (a,i)).hom]
  change _ ≫ r.hom.app _ = _
  rw [r.hom.naturality,h,Category.comp_id,Category.id_comp]
  rfl

variable {D : Type} [Category.{0} D]

lemma RestEdge.post {x : (G.box H).Rep C} (h : RestEdge x) (F : C ⥤ D) :
    RestEdge (x.post F) := by
  intro a i e
  exact (congrArg _ (h a i e)).trans (F.map_id _)

lemma RestEdge.row [Subsingleton H.Obj]
    {x y : (G.box H).Rep C} (a : RestEdge x) (b : RestEdge y)
    (i : H.Obj) (r : x.row i ≅ y.row i) : Nonempty (x ≅ y) := by
  let v : ∀ j, x.row j ≅ y.row j := fun j => by rw [Subsingleton.elim j i]; exact r
  refine ⟨Graph.Rep.isoMk (fun p => Graph.Rep.isoAt (v p.2) p.1) ?_⟩
  intro p q e
  cases e with
  | horizontal e j => exact (v j).hom.naturality e
  | @vertical p j k e =>
    obtain rfl : j = k := Subsingleton.elim ..
    rw [a,b,Category.id_comp,Category.comp_id]

def restExtend (x : G.Rep C) (H : Graph) : (G.box H).Rep C where
  obj p := x.obj p.1
  map e := by cases e with
    | horizontal e _ => exact x.map e
    | vertical => exact 𝟙 _

lemma restExtend_rest (x : G.Rep C) (H : Graph) : RestEdge (restExtend x H) :=
  fun _ _ _ => rfl

lemma restExtend_row (x : G.Rep C) (i : H.Obj) : (restExtend x H).row i = x := rfl

end

variable [SealLaw] [RoofLaw] {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

theorem reclaimIdle (h : Hinged H v) {K : Graph} [Subsingleton K.Obj]
    {T : DGCat.{0}} [Stable T] {J : Type}
    {q : J → Price T.triCat} {g : Diag (H.grove.graph.box K).shape T}
    {t : Seal { K := (H.grove.graph.box K).shape, T := T, I := J, price := q, eval := g }}
    (ht : t.Starts .direct) (complete : ∀ i, (q i).DirectComplete)
    (a : K.Obj) (rest : RestEdge t.gen.sketch)
    (n : Bight t.price t.gen.sketch) {j : Enh (cpx (Raw H v)) t.S}
    (r : ReadsRaw (t.gen.sketch.row a) j) (i : J) (pres : Whole (t.price i) j) :
    t.Spec .direct := by
  refine ht.rebase (fun i => ⟨fun _ => complete i, False.elim⟩) trivial i pres
    (fun _ x => Price.StrongSeq.finite x) ?_
  intro s _ α e d
  obtain ⟨v'⟩ := sketch_iso.mp ⟨e⟩
  rw [ReadsRaw.comp_sketch] at v'
  have ns := n.pull d v'
  have rst : RestEdge s.gen.sketch := by
    intro x y f
    apply ns.faithful d
    rw [α.h.map_id]
    exact rest.of_iso v' x y f
  let row : (s.gen.sketch.row a).post α.h ≅ t.gen.sketch.row a :=
    Graph.Rep.isoPre v' (Graph.row _ _ a)
  obtain ⟨k,rk,u⟩ := r.lift h (fun x y => n (x,a) (y,a)) d row
  let z := restExtend ((caught H v).post (cpx.ι _)) K
  refine ⟨k,z.diag,u,sketch_iso.mpr ?_⟩
  rw [ReadsRaw.comp_sketch, Graph.Rep.sketch_diag]
  exact ((restExtend_rest ((caught H v).post (cpx.ι _)) K).post k.h).row rst a rk.some

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
