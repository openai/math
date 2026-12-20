module

public import OAI.NumberTheory.RankCircuits.XL.EC.Garnet
public import OAI.NumberTheory.RankCircuits.XL.EC.Jasper
public import OAI.NumberTheory.RankCircuits.XL.EC.Catch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

def Shell (E : WeierstrassCurve ℚ) : Prop :=
  E.a₄ = 0 ∧ ∃ r : ℚ, E.a₆ = r^3*(-135/4)

theorem treasure [LowTide] [Ledge]
    {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (no3 : ¬Clear p3 E) (no5 : ¬Clear p5 E) :
    Shell E ∨ Garnet E.j ∨ Jasper E.j := by
  have gold := Catch.five_golden no5
  by_cases j : E.j = 0
  · exact .inl ⟨short_ja.mp j,richZero gold j⟩
  rcases Catch.three_cases no3 with c|⟨_,f⟩
  · exact .inr (.inl (Garnet.classify j gold c))
  · exact .inr (.inr (Jasper.classify j gold f))
