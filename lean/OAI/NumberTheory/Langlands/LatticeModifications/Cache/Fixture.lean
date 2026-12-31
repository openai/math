module
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-! # Fixture

A sparse part of a Grove resolving the full graph, with a stronger
coverage condition than fractional span: connection by zigzags of
single edges preserving width and rank, seen as iso by the scene.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open PIT DG _root_.CategoryTheory Filter

variable {I : Type} {M : Machine I} (G : Grove M)
variable {C : Type} [SmallCategory C] (X : G.graph.Rep C)
variable {H : Graph} (f : H.Map G.graph)

def Bolted {v w} (e : G.graph.edge v w) : Prop :=
  IsIso (X.map e) ∧ (G.grain v).width = (G.grain w).width ∧
    Filter.Tendsto (fun i =>
      (M.bench i).rank ((G.grain v).aux i) - (M.bench i).rank ((G.grain w).aux i))
      G.hedge.st.U.f (nhds 0)

structure Fixture [Preadditive C] : Prop where
  resolves : X.Resolves f
  zigzag v : ∃ a, Relation.EqvGen (fun i j => ∃ e : G.graph.edge i j, Bolted G X e) v (f.obj a)
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
