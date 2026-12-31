module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Free.WardVenue
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Completeness on a Ward

A Ward whose sun displays a complete price is itself
closed under error limits since the cost of the sun
arrow is continuous in arrow proximity.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG _root_.Filter Topology

variable {C : DGCat.{0}} [Stable C] {m : Mark C} {p : Price C.triCat}

private lemma ward_of_near (display : p.Display p m.h) (X : C.Obj)
    {Y : ℕ → C.Obj} (hy : ∀ i, m.Ward (Y i))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (near : ∀ i, (∃ f : Y i ⟶ X, p.cost f = a i) ∨ (∃ f : X ⟶ Y i, p.cost f = a i)) :
    m.Ward X := by
  apply p.cost_eq_zero_iff.mp
  apply le_antisymm _ (p.cost_nonneg _)
  apply ge_of_tendsto' (by simpa only [add_zero] using ha.add ha :
    Tendsto (fun i => a i + a i) atTop (𝓝 0))
  intro i
  have : IsIso (m.arrow (Y i)) := hy i
  rcases near i with ⟨f,e⟩|⟨f,e⟩
  · apply (p.cost_right_le f _).trans
    rw [m.naturality, p.cost_iso_comp, display.cost, e]
  · apply (p.cost_left_le _ (m.h.map f)).trans
    rw [← m.naturality, p.cost_comp_iso, display.cost, e]

lemma ward_complete (display : p.Display p m.h)
    (complete : p.Complete)
    {r : Price (C.full m.Ward).triCat}
    (d : r.Display p (C.ι m.Ward).h) :
    r.Complete := by
  let F := (C.ι m.Ward).h
  have : F.Full := (C.reindex_qff _).full
  have : F.Faithful := (C.reindex_qff _).faithful
  change r.Display p F at d
  constructor
  · intro Y f s
    obtain ⟨X,g,k,t⟩ := complete.direct (s.map d.exact d.mapBounded)
    let A : (C.full m.Ward).Obj := ⟨X,ward_of_near display X
      (Y := fun i => F.obj (Y i)) (fun i => (Y i).property) t
      (fun i => .inl ⟨g i,rfl⟩)⟩
    let l : ∀ i, F.obj (Y i) ⟶ F.obj A := g
    refine ⟨A,fun i => F.preimage (l i),fun i => F.map_injective ?_,?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage]
      exact k i
    · simp only [← d.cost, F.map_preimage]; exact t
  · intro Y f s
    obtain ⟨X,g,k,t⟩ := complete.inverse (s.map d.exact d.mapBounded)
    let A : (C.full m.Ward).Obj := ⟨X,ward_of_near display X
      (Y := fun i => F.obj (Y i)) (fun i => (Y i).property) t
      (fun i => .inr ⟨g i,rfl⟩)⟩
    let l : ∀ i, F.obj A ⟶ F.obj (Y i) := g
    refine ⟨A,fun i => F.preimage (l i),fun i => F.map_injective ?_,?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage]
      exact k i
    · simp only [← d.cost, F.map_preimage]; exact t

open Lab

lemma Free.complete {ι : Type} {L : Lab ι} {V : Venue L} {m : Mark V.C}
    (h : m.Free V) {z} (hz : z ∈ L.tube)
    (c : (V.P.price z).Complete) :
    (h.wing.P.price z).Complete :=
  ward_complete (h hz) c (h.display hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
