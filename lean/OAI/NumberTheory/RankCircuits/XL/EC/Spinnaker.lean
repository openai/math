module

public import OAI.NumberTheory.RankCircuits.XL.EC.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef Gal
open Nat (Primes)

def Clear (p : Primes) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ V : GRep p, Realizes E V ∧ V.Adequate

abbrev p3 : Primes := ⟨3,by decide⟩
abbrev p5 : Primes := ⟨5,by decide⟩

class Spinnaker : Prop where
  /-- The 3–5 switch itself. -/
  turn {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] {V : GRep p5} :
    Realizes E V → ∃ D : WeierstrassCurve ℚ,
      D.IsShortNF ∧ D.IsElliptic ∧ Clear p3 D ∧
        ∃ W : GRep p5, Realizes D W ∧ W.bar = V.bar
  /-- Exceptional cases. -/
  light {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] :
    ¬ Clear p3 E → ¬ Clear p5 E → Beacon E
