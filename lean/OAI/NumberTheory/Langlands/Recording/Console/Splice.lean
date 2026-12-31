module

public import OAI.NumberTheory.Langlands.Recording.Console.Play
public import OAI.NumberTheory.Langlands.Recording.Console.Plug

/-! Plugging twice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A B W : Room I C}

namespace Plug

variable (p : Plug A W B)

def twice : Plug A.twice W B.twice where
  left i := (bip.iso (p.left i) (p.left i)).trans ((tRight _).bipIso ..).symm
  right := p.right

theorem high : p.patch p.twice (hi A) = hi B := by
  change p.patch p.twice (knot _ _ (fun _ => bip.inl) (fun _ => aid _)) = _
  erw [patch_knot]
  funext i j
  change _ ⊗ₐ fuse (p.right j) (p.right j) (aid _) (aid _) = _
  rw [fuse_id]
  have : fuse (p.left i) (p.twice.left i) bip.inl (aid _) = bip.inl := by
    change (p.left i).hom ≫ₐ (tRight (W.left i)).map bip.inl ≫ₐ
      ((tRight _).bipIso ..).hom ≫ₐ bip.map (p.left i).inv (p.left i).inv = _
    simp
  exact congrArg (· ▷ₐ B.right j) this

theorem low : p.patch p.twice (lo A) = lo B := by
  change p.patch p.twice (knot _ _ (fun _ => bip.inr) (fun _ => aid _)) = _
  erw [patch_knot]
  funext i j
  change _ ⊗ₐ fuse (p.right j) (p.right j) (aid _) (aid _) = _
  rw [fuse_id]
  have : fuse (p.left i) (p.twice.left i) bip.inr (aid _) = bip.inr := by
    change (p.left i).hom ≫ₐ (tRight (W.left i)).map bip.inr ≫ₐ
      ((tRight _).bipIso ..).hom ≫ₐ bip.map (p.left i).inv (p.left i).inv = _
    simp
  exact congrArg (· ▷ₐ B.right j) this

theorem patch_shear (f : A.End) :
    p.twice.patch p.twice (A.shear f) = B.shear (p.patch p f) := by
  apply rows
  · rw [hi_shear, ← p.high, patch_chain, hi_shear]
  · rw [lo_shear, ← p.low, ← p.high, patch_chain, patch_chain, lo_shear, patch_add]

end Plug

variable [Abel C] [Measured C] [TensorMeasured C]
    {m : Motion I C} {L δ : ℝ}
    (z : Play m L δ A)
include z

theorem Play.patch (p : Plug A W B) (hw : W.Pos) : Play m L δ B :=
  ⟨z.good,p.pos z.pos hw⟩

omit [TensorMeasured C] in
theorem Play.patch_shear (p : Plug A W B) (hw : W.Pos) (f : A.End) :
    m.shear _ (p.patch p f) = m.shear _ f := by
  rw [Motion.shear, ← p.patch_shear]
  exact z.good.boost _ p.twice.boost _ z.twice.pos hw (auto_shear f)

end OAI.NumberTheory.Langlands.Recording.Console
