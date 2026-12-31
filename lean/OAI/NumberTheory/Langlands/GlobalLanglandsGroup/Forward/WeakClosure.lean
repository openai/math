module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Exists
public import OAI.NumberTheory.Langlands.Picard

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inputs
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Main
import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.RepresentationTheory.Langlands.FlathClosure

/-!
# Bounded-rank implication from existence alone

For downstream use independently of the construction (P6 purity/inverse).
-/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open RepresentationTheory.Langlands

attribute [local instance] canonical

theorem bounded (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [PrimeDistribution K] [HasPicard K] [Picard K] [PicardFinite K]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (N : ℕ∞)
    (h : ∀ {n : ℕ} [NeZero n], n ≤ N → ∀ π : UCusp F n, ∃ x : URep.Class (ZF K ι),
      MatchesX K ι π x ∧ x.Simple ∧ x.dim = n) :
    (∀ {n : ℕ} [NeZero n], n ≤ N → ∀ π : UCusp F n, MainAt K ι π) ∧
      WeakCorrTo K ι N ∧ TwistTo K ι N := by
  have := Satake.law
  have := hasFlath
  have := smallKernels K
  have := picardFrob K
  have hr {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :=
    main_of_matches (h hn) π π.eventually_satake_prod π.eventually_satake_dual π.eventually_satake_twist
  exact ⟨hr, corr_of_main hr⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
