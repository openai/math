module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.FacesAll.Tack
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross

/-!
# Faces on the cameo node
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Locket

open Set _root_.CategoryTheory AG Space Wall.Mint Node

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  (D : Locket p k σ n)
variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E] [Crossing p k n E]

abbrev input := Op (bounded p k σ D.dst D.a).toPt
abbrev output := Op (bounded p k σ D.src D.a).toPt

abbrev toss : D.input →ₗ[ℚ] D.output :=
  bounded.act (Corr.cross p k D.pre D.y D.x D.post)

variable [Orientation k] [MarkerOrientation p k n E] [JetOrientation p k n E]
  [ChainOrientation p k n E] [ChowCharge k]

variable (p k n E) in
class CameoLaw : Prop where
  faces {σ : E ≃ E} (D : Locket p k σ n) (x : D.input) :
    FacesAll D.stamp (D.west.pull (D.L.petal p k σ x))
      (D.east.pull (D.H.petal p k σ (D.toss x)))

end OAI.NumberTheory.Langlands.LatticeModifications.Locket
