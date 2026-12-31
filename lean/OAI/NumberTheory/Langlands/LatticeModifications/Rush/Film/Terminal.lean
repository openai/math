module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Calibration certificate for one terminal wage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N K}
  [Serre.Available.{0}]

abbrev rail {w} (h : (q.year w).Hum k) (m : Seal.Mode)
    (c F : Face) (t : Terrain l y) :
    (q.terminal (bareDepot K m) c F t w).Rail N :=
  Years.Hum.pad (x:=q.years fun _ => w) (fun _ => h) m c (q.pad F t)

/-- Calibration of a single terminal fee when there is active Patron.
Usage: supply year Hum and Grown independently, then rail really warm. -/
def Tariff.Ribbons {m : Seal.Mode} (a : q.Tariff (bareDepot K m))
    (k : TFun N K) (c F : Face) (t : Terrain l y) (w : ℝ) : Prop :=
  ∀ h : (q.year w).Hum k, a.fee c F t w ∈ (rail h m c F t).ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
