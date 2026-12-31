module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Via
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.OnAir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI

/-! Leaf method assembly. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections FundamentalCurve Analysis.Langlands.Energy

variable [HaveScene] [SizedAPI] [Arith.HaveCanSpec] [EnoughLocal]
  [WaveTheory.{0}] [HavePureJump]

theorem haveLeaf_of
    (hs : ∀ (B : Base) [B.Valid] [B.R.NeutralTensor], Audited B.R) :
    HaveLeaf where
  canopy {B} _ {T} _ q := by
    have r : ∃ C ≥ 0, Reception q C := by
      apply on_air
      · intro; exact hs B
      · intro
        obtain ⟨C,hc,h⟩ := climate q fun _ => inferInstance
        exact ⟨C,hc,fun k => h k⟩
    obtain ⟨C,hc,h⟩ := r
    exact canopy_of_reception hc h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
