module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Icicle

/-!
Ice charges bound on admitted crowns.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]

def IceLaw (f : Fleet R p) (l : S.Scope p) (c : Census) : Prop :=
  ∀ {L : Patch l} {h : L.Fit} {s : Spark l} {m : ℕ} (k : Crown (s.diadem h m)),
    c.accept k → Icicle f k

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
