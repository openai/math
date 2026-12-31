module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chain

/-! # Edge projection -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} (w : List (Step n E))

set_option backward.isDefEq.respectTransparency.types false in
def edge (i : Fin w.length) : chain p k w ⟶ chain p k [w.get i] where
  app x := Path.single _ _ _ (x.edge i i.isLt)
  naturality φ x := by
    apply ext
    intro j
    simp only [map_v,Path.single_v]
    split <;> rfl

@[reassoc (attr := simp)] lemma edge_src (i : Fin w.length) :
    edge p k w i ≫ src .. = vertex p k w i := rfl

@[reassoc (attr := simp)] lemma edge_tgt (i : Fin w.length) :
    edge p k w i ≫ tgt .. = vertex p k w (i+1 : ℕ) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.chain
