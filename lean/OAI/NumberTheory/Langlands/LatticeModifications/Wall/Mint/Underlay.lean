module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-!
# Smaller support under an operation billed on the cap

Hypotheses to apply issuance with certificate strictly before enlargement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {A : Type} [Preorder A] {X : Space k} {G : GD X} {s : Set X.Pt}

/-- At some node, y pulls to α if we enlarge support;
and after a step it even admits a representative on the strict
inverse-image support. -/
structure Underlay (T : Node.Tower k A) (a : A) (α : (T.obj a).E)
    {f : (T.obj a).space ⟶ X} (u : GD.Map (T.obj a).gd G f)
    (y : EO G s) : Prop where
  support : EO.Support G s
  smaller : ptMap f ⁻¹' s ⊆ (T.obj a).cap
  agrees : EO.pullLE u smaller y = α
  lifts : ∃ b, ∃ e : a ≤ b, ∃ z,
    EO.charge z = EO.pull ((T.step e).map.trans u) rfl y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint

end
