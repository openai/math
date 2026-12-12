module

public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailTransport
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic

/-!
# Cylinder-rule population

Assembly interface.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

open Circuit CAT Presentation Leakage

/-- Cylinder rule, uniform on arenas furnished with sufficiently compatible
RowMaps, Transmission and ThermalSystem. -/
def ExistsRule : Prop :=
  ∃ p, Rule p ∧
    ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
      {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
      [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
      pal.Tailed tailNorm → p A P.k

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
