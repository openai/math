module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.TradeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Mimic
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MimeLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TradeLawProof
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Fr.FramedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close

open EN Filter Compression

attribute [local instance]
  ShellProof.warpAPI ShellProof.shellAPI Compression.Closure.spliceAPI
  ShellProof.warpSharpAPI ShellProof.ripeAPI Digit.api Fr.api

public theorem setup_mimeLaw {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (t : Tuner) (h : Chassis c) :
    ∀ᶠ s in atTop,
      (∀ {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {G : Geo K}
        {Q : Choir A G p}, Q.Valid → ∀ {q : Setup A t h s}, q.Fits → q.MimeLaw Q) := by
  exact Rates.setup_mimeLaw t h

variable {p : Nat.Primes}

public theorem eventually_trades {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (t : Tuner) (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {K : LabelKit} {R : RateAtlas K} {G : Geo K}
        {Q : Choir R G p}, Q.Valid → Q.Trades t h m := by
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.eventually_trades t h

public theorem tradeLaw [GenericKit.{0}] [VelocityKit.{0}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    (hf : f.Rigorous) : f.TradeLaw := by
  exact hf.tradeLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close
