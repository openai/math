module

public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom

/-!
# Probability-normalized predicate systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

/-- A complete ranked predicate system on arrays, probability units. -/
structure Palette extends UnitPP ℝ where
  complete : toRankPP.Complete

attribute [instance] Palette.complete

instance : CoeOut Palette (UnitPP ℝ) := ⟨Palette.toUnitPP⟩

/-- Unary cuts of a palette. -/
abbrev Palette.Single (P : Palette) := P.pred Mat.one

@[simp] theorem Palette.rk_top_one (P : Palette) : rk (⊤ : P.Single) = 1 := P.len_one

example (P Q : Palette) (f : P.Emb Q) (x y : P.Single) :
    rk (f x ⊓ f y) = rk (x ⊓ y) := by rw [← f.app_inf, f.rk_app]

example (P : Palette) : CutOK P.Single := inferInstance

end OAI.NumberTheory.Langlands.GaloisReciprocity
