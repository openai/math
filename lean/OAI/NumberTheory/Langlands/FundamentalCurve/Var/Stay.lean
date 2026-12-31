module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Whole.StableAPI

/-!
# Whole-room stability
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Parlor Filter Topology
variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m n d : Machine D.P} {E F : N} {w w' : Ctx Noise}

namespace ModeAlg
variable (M)
lemma west {ι κ : Type} [Fintype ι] (Y : M.Sq ι) :
    M.sandwich (M.entry (@Sum.inl ι κ)) Y = fromBlocks Y 0 0 0 := by
  classical
  rw [sandwich_apply,M.entry_inl]
  simp
  ext (i|i) (j|j) : 1 <;> simp [mul_apply, Matrix.one_apply, apply_ite star]

lemma east {ι κ : Type} [Fintype κ] (Y : M.Sq κ) :
    M.sandwich (M.entry (@Sum.inr ι κ)) Y = fromBlocks 0 0 0 Y := by
  classical
  rw [sandwich_apply,M.entry_inr]
  simp
  ext (i|i) (j|j) : 1 <;> simp [mul_apply, Matrix.one_apply, apply_ite star]

end ModeAlg

namespace House
variable {H : House g V C}
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

lemma Built.whole (b : H.Built) (p : H.Pair) : (H.stage p).Whole where
  left := by
    intro w w' E F X hw pX J hJ t u cap
    let Q := H.hall (w.pair w') (E ⊗ₒ F)
    have refs := hJ.mono (fun _ h => (show (H.hall w E).Clear _ from h).seen)
    have z := (b.left w w' E F).cap b.resident pX refs cap
    change Q.Cap (M.sandwich (M.entry Sum.inl) X)
      (J.refMap (fun x => H.bare.rect x ⊤)) t _ at z
    simp only [M.west, west, ← (H.hall w' F).top_rank] at z
    exact z
  right := by
    intro w w' E F X hw pX J hJ t u cap
    let Q := H.hall (w.pair w') (E ⊗ₒ F)
    have refs := hJ.mono (fun _ h => (show (H.hall w' F).Clear _ from h).seen)
    have z := (b.right w w' E F).cap b.resident pX refs cap
    change Q.Cap (M.sandwich (M.entry Sum.inr) X)
      (J.refMap (fun x => H.bare.rect ⊤ x)) t _ at z
    simp only [M.east, east, ← (H.hall w E).top_rank] at z
    exact z

end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
