module

public import OAI.NumberTheory.RankCircuits.XL.EC.Flint
public import OAI.NumberTheory.RankCircuits.XL.EC.Mirror
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

def Spill (E : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] : Prop :=
  ∃ P : Pt (spread E F), Transcendental ℚ P.x

def Full {F : Type*} [Field F] (D : WeierstrassCurve F) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ P : ZMod n × ZMod n →+ Pt D, Function.Injective P

/-- Every field (here in Type) containing the roots of unity and supporting
a generic elliptic curve with full torsion also supports a nonconstant point. -/
def Beacon (E : WeierstrassCurve ℚ) : Prop :=
  ∀ {F : Type} [Field F] [CharZero F], Lights F →
    ∀ D : WeierstrassCurve F, ∀ [D.IsShortNF] [D.IsElliptic],
    Transcendental ℚ D.j → Full D → Spill E F
