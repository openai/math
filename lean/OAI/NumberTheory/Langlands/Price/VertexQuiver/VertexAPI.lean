module

public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef
public import OAI.NumberTheory.Langlands.DG.Quiver
public import OAI.NumberTheory.Langlands.DG.DGVertex
public import OAI.NumberTheory.Langlands.DG.Tri

/-!
# Changing vertex weights on quivers: statement

P4 vertices:diagram for a free quiver, with finitely many vertices
(possibly infinitely many arrows).
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open DG

class VertexQuiver : Prop where
  exists_price (G : DG.Graph) [Fintype G.Obj] {D : DGCat.{0}} [Stable D] [Stable (G.shape ⤇ D)]
    (Q : Price D.triCat) (k α : G.Obj → ℝ) (lo hi : ℝ) :
    Q.Complete → (∀ i, 0 < k i) → (∀ i, α i ∈ Set.Icc lo hi) → hi-lo ∈ Set.Ico 0 1 →
    ∃ P : Price (G.shape ⤇ D).triCat,
      P.Vertex (D := fun _ => D.triCat) (fun _ => Q) (fun i => (vert D i).h) k α lo hi

end OAI.NumberTheory.Langlands.Price
