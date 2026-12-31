module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Results
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Chorus
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Pulse
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.PNT.ClosureEuler
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

/-! # Assembly: prime sums, near identity, places induction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open GlobalLanglandsGroup HeckeLFunctions

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] spine

theorem results : Results := by
  have := EnoughSpectra.proved
  have := reciprocitySpine
  have := backbone
  have := PNT.eulerPNT
  have := PNT.sharpChebotarev
  obtain ⟨B, hB, T, hT⟩ := Closure.existsTower
  let e : ClosureHom ℚ ℚ := .of (algebraMap _ _)
  exact {
    prime := statistic T
    cheb := counts
    near := chorus e (pulse T e)
    rules := fun ι v f => prove_rules ι v f
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

