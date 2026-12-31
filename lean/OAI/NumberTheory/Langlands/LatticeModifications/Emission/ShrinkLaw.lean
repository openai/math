module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Shrink

/-!
# Backward resize law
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
  (ν : ∀ i, (x i).bench.S.Move)

/-- Eligibility for backward transport, using a given motion. -/
structure Shrinks : Prop extends x.Shrinkage U a b where
  small : (x.resize a).Grown U p s F m
  large : (x.resize b).Grown U p s F m
  fits : x.FitsBack U a b ν

variable {x U a b p s F m ν}

omit [Serre.Available] in
theorem Shrinks.enlarges (h : x.Shrinks U a b p s F m ν) :
    x.Enlarges U a b p s F m :=
  ⟨h.toGrowth, h.small, h.large⟩

theorem Shrinks.twirls (h : x.Shrinks U a b p s F m ν) :
    x.shrinkTwirls U a b F m ν := h.toShrinkage.twirls h.fits F m

abbrev Shrinks.recast (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) :=
  (((x.resize a).scene U F m).gen c).pre (h.twirls.seeds F.plainHead.eff)

structure Shrinks.Valid (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) : Prop where
  points : ((x.resize b).scene U F m).Points c ((x.resize a).venue U c F m) (.id _)
    (h.recast c) 1 (x.shrink U a b c F m ν)
  back (Y) : Nonempty ((x.enlarge U a b c F m).obj
    ((x.shrink U a b c F m ν).obj Y) ≅ Y)

end Years

class ShrinkLaw : Prop where
  valid [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m ν}
    (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) :
    h.Valid c

alias Years.Shrinks.valid := ShrinkLaw.valid

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
