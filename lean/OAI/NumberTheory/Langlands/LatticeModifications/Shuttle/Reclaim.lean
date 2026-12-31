module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Rebase
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Bight
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal

/-!
# Recovering the sealing spec (e.g. for a subfamily of prices)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open PIT

variable [SealLaw] [RoofLaw]
  {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

theorem reclaim (h : Hinged H v) {T : DGCat.{0}} [Stable T] {J : Type}
    {q : J → Price T.triCat} {g : Diag H.grove.graph.shape T}
    {t : Seal { K := H.grove.graph.shape, T := T, I := J, price := q, eval := g }}
    (ht : t.Starts .direct) (complete : ∀ i, (q i).DirectComplete)
    (n : Bight t.price t.gen.sketch) {j : Enh (cpx (Raw H v)) t.S}
    (r : ReadsRaw t.gen.sketch j) (i : J) (pres : Whole (t.price i) j) :
    t.Spec .direct := by
  refine ht.rebase (fun i => ⟨fun _ => complete i, False.elim⟩) trivial i pres
    (fun _ x => Price.StrongSeq.finite x) ?_
  intro s _ α e d
  obtain ⟨a⟩ := sketch_iso.mp ⟨e⟩
  rw [ReadsRaw.comp_sketch] at a
  obtain ⟨k,rk,u⟩ := r.lift h n d a
  exact ⟨k,_,u,rk.diag⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
