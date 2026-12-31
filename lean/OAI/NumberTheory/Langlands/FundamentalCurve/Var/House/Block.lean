module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House

/-!
# Rectangles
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

namespace House
variable {H : House g V C}
variable {α : Sb (H.hallWord w E)} {β : Sb (H.hallWord w' F)}

lemma west (α : Sb (H.hallWord w E)) :
    H.bare.rect α (⊤ : Sb (H.hallWord w' F)) = (H.bare.cells w w' E F).left α := by
  rw [← Stage.cells_rect,IndepPair.rect_top]

lemma east (β : Sb (H.hallWord w' F)) :
    H.bare.rect (⊤ : Sb (H.hallWord w E)) β = (H.bare.cells w w' E F).right β := by
  rw [← Stage.cells_rect,IndepPair.top_rect]

lemma width [SurfaceTheorem] (α δ : Sb (H.hallWord w E)) :
    rdist (H.bare.rect α (⊤ : Sb (H.hallWord w' F))) (H.bare.rect δ ⊤) ≤
      rdist α δ * len N (D.purse w' ⊗ₒ F) := by
  rw [west,west, ← (H.hall w' F).top_rank]
  let f := (H.bare.cells w w' E F).leftHom
  rw [mul_comm]; exact (f.rdist_apply α δ).le

lemma height [SurfaceTheorem] (β δ : Sb (H.hallWord w' F)) :
    rdist (H.bare.rect (⊤ : Sb (H.hallWord w E)) β) (H.bare.rect ⊤ δ) ≤
      rdist β δ * len N (D.purse w ⊗ₒ E) := by
  rw [east,east, ← (H.hall w E).top_rank]
  let f := (H.bare.cells w w' E F).rightHom
  rw [mul_comm]; exact (f.rdist_apply β δ).le

namespace Built
variable (b : H.Built)
include b

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

lemma block (ha : (H.hall w E).Clear α) (hb : (H.hall w' F).Clear β) :
    let Q := H.hall (w.pair w') (E ⊗ₒ F)
    Q.Clear (H.bare.rect α β) ∧
    Q.form (H.bare.rect α β) =
      fromBlocks (rk β • (H.hall w E).form α) 0 0 (rk α • (H.hall w' F).form β) := by
  intro Q
  have a := (b.left w w' E F).seen ha.seen
  have d := (b.right w w' E F).seen hb.seen
  rw [west] at a; rw [east] at d
  have r : Q.Seen (H.bare.rect α β) := by
    rw [← Stage.cells_rect]; exact a.inf d
  let Z := fromBlocks (rk β • (H.hall w E).form α) 0 0 (rk α • (H.hall w' F).form β)
  have eq (x) : Q.main x (H.bare.rect α β) = ↑(M.eval Z (M.square x)) := by
    obtain ⟨_,_,_,p,s,t,h⟩ := b.rectangles w w' E F x
    refine (Hire.agree_cut (Q.hires _) t r).trans ?_
    rw [h _ _ _ _ (ha.hire b.resident p) (hb.hire b.resident s)]
    apply congrArg (fun x : ℝ => (x:EReal))
    unfold Z glow
    rw [M.eval_comm _ (M.square x), M.eval_fromBlocks_zero,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      M.eval_comm _ (M.square (x ∘ Sum.inl)), M.eval_comm _ (M.square (x ∘ Sum.inr))]
    rw [mul_comm (rk β), mul_comm (rk α)]
    rfl
  have c : Q.Clear (H.bare.rect α β) := ⟨r,by simp [eq]⟩
  refine ⟨c, c.eq b.resident ?_ eq⟩
  change Z.IsHermitian
  unfold Z
  rw [Matrix.IsHermitian,fromBlocks_conjTranspose,conjTranspose_smul,conjTranspose_smul,
    (ha.herm b.resident).eq,(hb.herm b.resident).eq]
  simp

end Built
end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
