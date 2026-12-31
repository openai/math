module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Forward transport law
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

/-- Eligibility for forward resize at a station. -/
structure Enlarges : Prop extends x.Growth U a b where
  src : (x.resize a).Grown U p s F m
  tgt : (x.resize b).Grown U p s F m

variable {x U a b p s F m}

abbrev Enlarges.recast (h : x.Enlarges U a b p s F m) (c : Seal.Mode) :=
  (((x.resize b).scene U F m).gen c).pre
    ((h.toGrowth.includes F m).seeds F.plainHead.eff)

end Years

class EnlargeLaw : Prop where
  points [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m}
    (h : x.Enlarges U a b p s F m) (c : Seal.Mode) :
    ((x.resize a).scene U F m).Points c ((x.resize b).venue U c F m) (.id _)
      (h.recast c) 1 (x.enlarge U a b c F m)

alias Years.Enlarges.points := EnlargeLaw.points

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
