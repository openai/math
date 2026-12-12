module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Test
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Sub
public import Mathlib.RingTheory.Finiteness.Defs
import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
import OAI.NumberTheory.Transcendence.Geo.Betti.Detect
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! # A finite set of test simplices detects a cell -/

noncomputable section

open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Betti

namespace Test

variable {C : Type*} [Category* C] (A : Cell C) (F : C ⥤ Test)
variable (k : Type) [Field k] (n : ℤ)

private def restriction : F ⋙ simplices ⟶ singDiagram (F ⋙ forget) :=
  Functor.whiskerLeft F (Functor.whiskerRight unit simplices)

public lemma exists_detect (h : ∀ i, (F.obj (A.X i)).Good)
    [Module.Finite k ((A.coh (via (F ⋙ forget) k)).H n)] :
    ∃ S : Finset (SS.CellGen A (F ⋙ simplices) n),
    ∀ x, (A.coh (via (F ⋙ forget) k)).Cycle (i := n) x →
      (∀ g ∈ S, SS.evalCell x g.i g.q ((F.obj _).eval g.s) = 0) →
      (A.coh (via (F ⋙ forget) k)).Bdry x := by
  let f := A.cohNat (SS.viaPull k (restriction F))
  have hf : f.Qiso := A.qiso_cohNat fun i => (h i).qiso_incl
  have lin : f.Linear k := (SS.cellNat A (restriction F)).pull_linear k
  obtain ⟨S,e⟩ := Frame.exists_detect (SS.cellFrame A (F ⋙ simplices))
    (f.HLinear lin n) (hf n).1
  exact ⟨S, fun x hx h0 =>
    (Cx.cl_eq_zero hx).mp (e _ _ (hx.map f) (f.H_cl hx).symm h0)⟩


/-- A finite set of test simplices detects degree-n cohomology in the sense
that any subcell containing their images has injective restriction. -/
public lemma exists_detect_subcell (h : ∀ i, (F.obj (A.X i)).Good)
    [Module.Finite k ((A.coh (via (F ⋙ forget) k)).H n)] :
    ∃ S : Finset (SS.CellGen A (F ⋙ simplices) n),
    ∀ (B : A.Subcell), (∀ i, IsEmbedding (F.map (B.f i)).map) →
      (∀ g ∈ S, ∀ p, (F.obj _).eval g.s p ∈ Set.range (F.map (B.f g.i)).map) →
      Function.Injective ((Cell.pull (via (F ⋙ forget) k) B.incl).H n) := by
  obtain ⟨S,det⟩ := exists_detect A F k n h
  refine ⟨S, fun B emb hs => B.injective_pull_H n
    (fun i _ => Betti.pull_surjective _ (emb i).injective)
    (fun x hx h0 => det x hx fun g hg => ?_)⟩
  choose t ht using hs g hg
  have hc : Continuous t :=
    (emb g.i).continuous_iff.mpr (by
      rw [Function.comp_def, funext ht]
      exact ContinuousMap.continuous _)
  let u := (F.map (B.f g.i)).map
  have e : u.comp ⟨t,hc⟩ = (F.obj _).eval g.s := ContinuousMap.ext ht
  rw [← e]
  change Betti.SS.eval g.q rfl (((via (F ⋙ forget) k).map (B.f g.i).op).f _ (x.val g.i g.q)) ⟨t,hc⟩ = _
  rw [← B.val_pull_incl, h0]; rfl

end Test
end OAI.NumberTheory.Transcendence.Betti
