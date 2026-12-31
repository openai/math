module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Uniqueness
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # No ambiguity in evaluating relative to raw readings -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence
open _root_.CategoryTheory DG Pair.Illum Gear

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {S : Test ι} {G : Graph}
    {m : Seal.Mode} {A : DGCat.{0}} [Stable A] {p : (ι → ℂ) → Price A.triCat}
    {g : G.Rep A.Obj}

def Watch.Attuned {M : Metal} {R : Roll G S.Packet M.C.Obj}
    (x y : Watch d M R p g) :=
  ∃ i, (ofMap x.view).Gel (ofMap y.view) i ∧
    ∀ t,
      let α : x.seen t ≅ y.seen t := Functor.isoWhiskerRight i (S.atPacket M.C t).h
      (x.gear t).Gel (y.gear t) α ∧
        ∀ j h, α.hom.app (g.obj j) ≫ (y.iso j t h).hom = (x.iso j t h).hom

variable [RoofLaw] [Gels] {H : Heart} {Y : Mint H} {R : Roll G S.Packet H.C}

theorem Canonical.unambiguous
    (k : Canonical d S G Y.metal (R.post Y.up) m A p g)
    (x y : Watch d Y.metal (R.post Y.up) p g) :
    x.Attuned y := by
  have v : (S.portrait Y.metal).Positive (R.post Y.up) :=
    ⟨k.1,fun _ => (Y.lift _).2⟩
  have u := k.2.choose_spec.1.tester.resolves
  obtain ⟨j,r⟩ := (Test.clean u).agree v x.frame y.frame
  obtain ⟨i,b,rfl⟩ := k.joins x y j
  exact ⟨i,b,fun _ => ⟨b.post _,fun a h => r a _ h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
