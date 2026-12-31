module

public import OAI.NumberTheory.Langlands.Price.SummitComplete
public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef
public import OAI.NumberTheory.Langlands.DG.OrdinaryJ
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Underlying
import OAI.NumberTheory.Langlands.Price.LayerDiagram
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-!
# Finite-vertex theorem (P4 vertices:diagram)

The insertion assertion also follows for any insertion functor, directly
from Vertex.single_high / single_low.
-/

namespace OAI.NumberTheory.Langlands.Price

open DG CategoryTheory Limits

/-- Changing the weights of diagrams indexed by a category J with
finitely many objects. `k` is the modulus; `α` lifted argument in half-turns;
`lo,hi` are the ends of an interval containing those arguments.

We also exhibit insertion functors carrying cuts to cuts with the
prescribed shift, in case arrows both ways force the objects equal
(e.g. Kronecker).
-/
public theorem diagram_theorem
    {D : DGCat.{0}} [Stable D] (P : Price D.triCat) (c : P.SummitComplete)
    {J : Type} [Category.{0} J] [Fintype (ordinary J).Obj]
    (k α : (ordinary J).Obj → ℝ) (lo hi : ℝ) (hk : ∀ i, 0 < k i)
    (ha : ∀ i, α i ∈ Set.Icc lo hi) (hw : hi-lo ∈ Set.Ico 0 1) :
    ∃ Q : Price (ordinary J ⇉ D).triCat,
      Q.SummitComplete ∧
      Q.Vertex (D := fun _ => D.triCat) (fun _ => P) (fun i => (vert D i).h)
        k α lo hi ∧
      ((∀ x y : J, (x ⟶ y) → (y ⟶ x) → x = y) →
        ∀ i : (ordinary J).Obj, ∃ F : Enh D (ordinary J ⇉ D), DG.Exact F.h ∧
          ((vert D i).post D.bar).obj F = (DG.Strict.id D).enh ∧
          (∀ X j, j ≠ i → IsZero ((F.ob X).ob j)) ∧
          (∀ X p, Q.High p (F.ob X) ↔ P.High (p - α i) X) ∧
          (∀ X p, Q.Low p (F.ob X) ↔ P.Low (p - α i) X)) := by
  have := deformation_closed
  obtain ⟨Q,v⟩ := vertex_nonpos (K := ordinary J) (lin.nonpos _) P
    (P.summitComplete_iff.mp c) k α lo hi hk ha hw
  refine ⟨Q,Q.summitComplete_iff.mpr v.complete, v, fun h i => ?_⟩
  obtain ⟨F,ef,e,z⟩ := ordinary_insertion (D := D) h i
  have a X : (vert D i).h.obj (F.ob X) = X :=
    congrArg (fun G : Enh D D => G.ob X) e
  refine ⟨F,ef,e,z,fun X p => ?_, fun X p => ?_⟩
  · exact (v.single_high i (z X) p).trans (by rw [a])
  · exact (v.single_low i (z X) p).trans (by rw [a])

end OAI.NumberTheory.Langlands.Price
