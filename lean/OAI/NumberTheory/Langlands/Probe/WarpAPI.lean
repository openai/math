module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.DG.TensorShape

/-!
# Sum-axes map on probe shapes (seam)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

class WarpAPI : Prop where
  warp (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) :
    ∃ r : ((shape G d).tensor (shape G e)).Hom (shape G (Sum.elim d e)),
      ∀ x y, r.obj (corner d x, corner e y) = corner (Sum.elim d e) (Sum.elim x y)

end OAI.NumberTheory.Langlands.Probe
