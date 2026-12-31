module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Transcript
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Press release API

Pressure at the abstract-lab level given a transcript linking it to
a rigorous fleet. Separates the arithmetic-prerequisites closure from
the geometric/pressure closure; the actual main result needs the
concrete lab.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

variable [Flume] [GenericKit.{0}] [VelocityKit.{0}]

def Release : Prop :=
  ∃ min, ∀ (F : Type) [Field F] [NumberField F] (S : FieldSetup F)
    (p : Nat.Primes) (l : S.Scope p)
    {K : LabelKit} {R : RateAtlas K} (g : Fleet R p),
    g.Rigorous → g.SweepLaw.{0} →
    ∀ (Λ : Lab S p) (w : Word l),
      Transcript g Λ w → Gazette w Λ min

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
