module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Calm through formation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

namespace Fountain

/-- At a unilateral exposure. -/
structure Source (border : Legend.Patch l) (A : B.Stage c) (t : Terrain l y)
    (j : ℕ) : Prop where
  active : A.Active border t j
  fits : t.Fits c

structure Quiet (f : q.Fountain D) (border : Legend.Patch l) : Prop where
  calm {I J : Type} {U : UFrame I} {V : UFrame J}
    {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
    {c : Face} {B : Forecourt l} {A : B.Stage c} {y} {t : Terrain l y} {j}
    {W : J → ℝ} {k : Shift x b (q.finalYears W)}
    {i : R.Pad U} {r e d s} :
    Source border A t j → Tendsto W V.f atTop →
    q.Shot e d s c c (fun _ => t) W k i r →
    (f.flow A t W k i r).Calm

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
