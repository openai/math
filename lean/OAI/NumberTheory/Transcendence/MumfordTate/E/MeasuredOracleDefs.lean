module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleDefs

/-!
# Effective interface: orbit theorem via measurements

Only a complexity bound for the measurement is needed to produce the
`OrbitOracle` (finite candidate list), even without representation data.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E
open Matrix Groups Effective

class MeasuredOracle : Prop where
  can : Can (
    ALL (T F : Type) [DecidableEq T] [Fintype T] [ERep T] [DecidableEq F] [Fintype F]
      (C : L.Core T F) (ρ : GQ →* GL T ZHat) (_ : Continuous ρ) (_ : L.AllLevels C ρ)
      (H : Subgroup GQ) (_ : IsOpen (H : Set GQ)),
    finData T ⟶ₑ
    INPUT B D : ℕ, ALL (_ : C.Complexity B) (_ : H.index ≤ D),
    OrbitOracle (glDual.comp (ρ.comp H.subtype)))

end OAI.NumberTheory.Transcendence.MumfordTate.E
