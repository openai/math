module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceTensor
public import OAI.NumberTheory.Langlands.BiproData
public import OAI.NumberTheory.Langlands.AbelBipro

/-! # Tensoring boards -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Board

open ED Space
open scoped Ac

variable {C : Ac} [Tensor C] [Space C] [SpaceTensor C] {X Y : C}
variable {G : Type} [AddCommGroup G] [Finite G]

/-- Amplifying by tensoring on the left. -/
@[instance_reducible] def amp (a : Board G X) (Y : C) : Board G (Y ⊗ₒ X) where
  cell := Y ⊗ₒ a.cell
  split := ((tLeft Y).mapBipro a.split.data).toOn

lemma amp_move (a : Board G X) (Y : C) (u f) :
    (a.amp Y).grid.move u f = Y ◁ₐ a.grid.move u f := by
  refine (a.amp Y).split.ext_out fun p => ?_
  rw [incl_move]
  change _ • (Y ◁ₐ a.split.incl (p + u)) = Y ◁ₐ a.split.incl p ≫ₐ _
  rw [tMap_seq_tMap, Mor.aid_seq, incl_move, tMap_smul]

variable {d e : Type} [Finite d] [Finite e]
variable (a : Board (d → G) X) (b : Board (e → G) Y)

/-- Joint board by indexing on a sum. -/
@[instance_reducible] def tensor : Board (d ⊕ e → G) (X ⊗ₒ Y) where
  cell := a.cell ⊗ₒ b.cell
  split := (a.split.data.tensor b.split.data).toOn.reindex <| Equiv.sumArrowEquivProdArrow ..

lemma tensor_move (u : d ⊕ e → G) (f : (d → G) → K0) (g : (e → G) → K0) :
    (a.tensor b).grid.move u (fun p => f (p ∘ Sum.inl) * g (p ∘ Sum.inr)) =
      a.grid.move (u ∘ Sum.inl) f ⊗ₐ b.grid.move (u ∘ Sum.inr) g := by
  refine (a.tensor b).split.ext_out fun p => ?_
  rw [incl_move]
  change _ = (a.split.incl (p ∘ Sum.inl) ⊗ₐ b.split.incl (p ∘ Sum.inr)) ≫ₐ _
  rw [tMap_seq_tMap, incl_move, incl_move, smul_tMap, tMap_smul, ← mul_smul]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Board
