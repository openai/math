module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trades
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Uniform trades law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

def Fleet.TradeLaw (f : Fleet R p) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c),
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → D.choir.Trades D.tuner h m

end OAI.NumberTheory.Langlands.LatticeModifications
