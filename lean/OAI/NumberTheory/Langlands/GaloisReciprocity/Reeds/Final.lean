module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Reed.Probe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Seed
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.ArchGL.Injectivity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.SeedProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.ProbeProof

/-! # Long strings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical
attribute [local instance] spine

theorem seed : Seed := by
  have := ArchGL.haveInjectivity
  exact seed_of Spine.st fun K => ScRec.formal K

theorem long_strings (F : Type) [Field F] [NumberField F] (q : Nat.Primes)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : Even n) :
    ∃ X : FRep (QpBar p) (AbsGal F), Reed q n X := by
  have := reciprocitySpine
  have := backbone
  obtain ⟨_, _, T, _⟩ := Closure.existsTower
  exact reed_exists T.K F q seed hn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
