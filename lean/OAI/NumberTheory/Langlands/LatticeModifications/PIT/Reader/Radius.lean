module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VigilSight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

/-! The sight conditions in a reader. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

variable {I D : Type} {M : Machine I} (r : Reader M D) (U : UFrame I)

def Sight : Prop :=
  ∀ p b, M.SmallWire U p.box b → len _ (r.obj p) ≤ b

def Visible (c : Sun M) (δ : ℝ) : Prop :=
  ∀ p b, M.SmallWire U p.box b →
    len _ (r.obj p) - (len _).rk (r.map p p (c.glimmer _)) ≤ δ * b

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
