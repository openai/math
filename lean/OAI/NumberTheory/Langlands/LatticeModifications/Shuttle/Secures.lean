module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ReclaimIdle
public import OAI.NumberTheory.Langlands.Price.GenAbstract
import OAI.NumberTheory.Langlands.Show

/-!
# From sealing to the hypothesis of the whole-script criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open PIT

private lemma split {B : SealBase} {t : Seal B} (ht : t.Spec .direct)
    (inh : Nonempty B.I)
    {L : DGCat.{0}} [Stable L] {Q : B.I → Price L.triCat} {G : Enh L t.S}
    (c : ∀ i, (Q i).DirectComplete) (d : ∀ i, (Q i).Display (t.price i) G.h)
    {k : Diag B.K L} (e : G.comp k ≅ t.gen) :
    ∃ F : Enh t.S L, Nonempty (G.comp F ≅ t.S.eta) ∧
      Nonempty (F.comp t.gen ≅ k) ∧ ∀ i, (t.price i).Display (Q i) F.h := by
  have p i := DMap.shows_one.mpr ((d i).of_iso (DMap.hMk _).symm)
  have a i := DMap.shows_one.mpr ((Price.Display.refl (t.price i)).of_iso (DMap.hId _).symm)
  obtain ⟨F,⟨g⟩,f⟩ := ht.lift (Seal.ready_of_shows inh
    (fun i => ⟨fun _ => c i,False.elim⟩) ht.complete p a)
    (k := k) ⟨(k.pre _).h.mapIso (DMap.mkRepIso G) ≪≫ e ≪≫
      eqToIso (DGCat.Obj.eta_comp _).symm ≪≫ (t.gen.pre _).h.mapIso (DMap.repId _).symm⟩
  let v : G.comp F ≅ t.S.eta :=
    (F.pre _).h.mapIso (DMap.mkRepIso G).symm ≪≫ g ≪≫ DMap.repId _
  refine ⟨F,⟨v⟩,f,fun i => Price.Display.of_iso ?_ (DMap.hMk _)⟩
  apply DMap.shows_one.mp (DMap.shows_of_trans (p i) ?_)
  rw [mul_one, ← DMap.mk_comp, DMap.mk_eq.mpr ⟨v⟩, DMap.mk_eta]
  exact a i

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M} {K : Graph}

@[instance_reducible]
def hanger (H : Hedge M) (v : Viewer M) (K : Graph) :=
  (restExtend ((caught H v).post (cpx.ι _)) K).diag

lemma reads_hanger {D : DGCat.{0}} (a : K.Obj) (k : Enh (cpx (Raw H v)) D) :
    ReadsRaw ((k.comp (hanger H v K)).sketch.row a) k := by
  rw [ReadsRaw.comp_sketch, hanger, Graph.Rep.sketch_diag]
  exact ⟨Iso.refl _⟩

variable [Subsingleton K.Obj]

lemma ReadsRaw.hangs {D : DGCat.{0}} {a : K.Obj} {j : Enh (cpx (Raw H v)) D}
    {g : Diag (H.grove.graph.box K).shape D}
    (r : ReadsRaw (g.sketch.row a) j) (s : RestEdge g.sketch) :
    Nonempty (j.comp (hanger H v K) ≅ g) := by
  apply sketch_iso.mpr
  rw [ReadsRaw.comp_sketch, hanger, Graph.Rep.sketch_diag]
  exact ((restExtend_rest ((caught H v).post (cpx.ι _)) K).post j.h).row s a r.some

theorem secures [MoritaLaw] (h : Hinged H v)
    {T : DGCat.{0}} [Stable T] {J : Type} (inh : Nonempty J)
    {q : J → Price T.triCat} {g : Diag (H.grove.graph.box K).shape T}
    {t : Seal { K := (H.grove.graph.box K).shape, T := T, I := J, price := q, eval := g }}
    (ht : t.Spec .direct)
    (a : K.Obj) (rest : RestEdge t.gen.sketch)
    (n : Bight t.price (t.gen.sketch.row a)) {j : Enh (cpx (Raw H v)) t.S}
    (r : ReadsRaw (t.gen.sketch.row a) j) :
    Price.Sealed t.price j := by
  rintro L _ Q G c d k ⟨e⟩
  let z := k.comp (hanger H v K)
  let b : G.comp z ≅ t.gen := eqToIso (DGCat.Obj.comp_assoc ..).symm ≪≫
    ((hanger H v K).pre _).h.mapIso e ≪≫ (r.hangs rest).some
  obtain ⟨β,g,⟨f⟩,p⟩ := split ht inh c d b
  refine ⟨β,g,?_,p⟩
  obtain ⟨l⟩ := sketch_iso.mp ⟨b⟩
  obtain ⟨m⟩ := sketch_iso.mp ⟨f⟩
  rw [ReadsRaw.comp_sketch] at l m
  let i : (z.sketch.row a).post G.h ≅ t.gen.sketch.row a :=
    Graph.Rep.isoPre l (Graph.row _ _ a)
  let o : (t.gen.sketch.row a).post β.h ≅ z.sketch.row a :=
    Graph.Rep.isoPre m (Graph.row _ _ a)
  exact (reads_hanger a k).unique h (n.pull d i).noNeg (r.post o)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
