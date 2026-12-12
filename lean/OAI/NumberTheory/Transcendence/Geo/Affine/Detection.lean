module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.SA.SchemeLow
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Betti.DetectCell

/-! # Detection on a thin support
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Geo Geo.SA Betti

private lemma envelopes {ι α : Type} (X : ι → Scheme.{0}) (n : ι → ℤ)
    (index : α → ι) (t : ∀ a, Set (X (index a)))
    (low : ∀ a, (X (index a)).Low (t a) (n (index a)))
    (s : Finset α) :
    ∃ u : ∀ i, Set (X i), (∀ i, (X i).Low (u i) (n i)) ∧ ∀ a ∈ s, t a ⊆ u (index a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => .empty, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨u, hu, sub⟩ := ih
    let v := Function.update (fun i => (∅ : Set (X i))) (index a) (t a)
    refine ⟨fun i => u i ∪ v i, fun i => (hu i).union ?_, ?_⟩
    · obtain rfl|ne := eq_or_ne i (index a)
      · simpa [v] using low a
      unfold v
      rw [Function.update_of_ne ne]
      exact .empty
    · intro b hb
      obtain rfl|h := Finset.mem_insert.mp hb
      · simp [v]
      exact (sub b h).trans Set.subset_union_left

theorem Detection.assemblyStep [QE] [SATopology] [Cell.HBFinite] : Detection := by
  intro K _ _ _ s A n
  let F := anTest ∅ (Sp.pt s)
  have : Module.Finite ℚ ((A.coh (via (F ⋙ Test.forget) ℚ)).H n) :=
    Cell.HBFinite.finite A (Sp.pt s) n ℚ
  obtain ⟨S,hS⟩ := Test.exists_detect_subcell A F ℚ n
    (fun i => anTest_good (sp_const _) (A.X i))
  let t (g : SS.CellGen A (F ⋙ Test.simplices) n) :=
    Set.range (fun p => ((F.obj _).eval g.s p).val.support)
  have low (g) : (A.X (SS.CellGen.i g)).X.Low (t g) (n - A.deg g.i) := by
    have h : SA ∅ (Y := (A.X g.i).pt (Sp.pt s)) (fun p => (F.obj _).eval g.s p) :=
      ok_test.mp ⟨g.s,rfl⟩
    exact (h.val.low).mono (by have := g.h; omega)
  obtain ⟨u, hu, sub⟩ := envelopes (fun i => (A.X i).X) (fun i => n - A.deg i)
    SS.CellGen.i t low S
  refine ⟨u, hu, fun B closed hs => hS B (fun i => (B.f i).isEmbedding_pt (Sp.pt s))
    (fun g hg p => ?_)⟩
  exact ((B.f g.i).mem_range_analytic_pt ((F.obj _).eval g.s p)).mpr
    (hs g.i (sub g hg ⟨p,rfl⟩))


end OAI.NumberTheory.Transcendence.TopAffine
