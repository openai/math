module

public import OAI.NumberTheory.Langlands.PNT.PicardNet.Picard
import OAI.NumberTheory.Langlands.PNT.Net.PicardProof
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.PicardQuotient
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.Analysis.Langlands.Pontryagin.PontryaginDensity

/-!
# Picard closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

theorem picardNet : PicardNet := by
  have := heckePNT
  constructor
  intro F _ _ U ho hne s hs a b hab
  refine Net.picard ?_ (IdeleClass.modulus_split F) ho hne hs hab
  intro x y h
  by_contra! hn
  exact h (Pontryagin.bidual_homeo.injective (PontryaginDual.ext fun χ => hn χ))

end OAI.NumberTheory.Langlands.PNT
