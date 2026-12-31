module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw

/-!
# Role enlargement law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I}
variable (x : Years K S) (U : UFrame I) (a b : x.Layouts)
  (p : x.Buttons) (s : ℕ → ℕ) (c : Seal.Mode) (F : Face) (m : S.Records)

/-- Seed region unchanged; allow changing roles. -/
structure RoleGrowth : Prop extends x.Growth U a b where
  back : ∀ᶠ i in U.f, (b i).regionSeed ≤ (a i).regionSeed

structure Reroles : Prop extends x.RoleGrowth U a b where
  src : (x.resize a).Grown U p s F m
  tgt : (x.resize b).Grown U p s F m

variable {x U a b p s F m}

omit [Serre.Available] in
theorem Reroles.enlarges (h : x.Reroles U a b p s F m) :
    x.Enlarges U a b p s F m :=
  ⟨h.toGrowth, h.src, h.tgt⟩

end Years

class ReroleLaw : Prop where
  iso [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m} :
    x.Reroles U a b p s F m → IsIso (x.enlarge U a b .direct F m)

alias Years.Reroles.iso := ReroleLaw.iso

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
