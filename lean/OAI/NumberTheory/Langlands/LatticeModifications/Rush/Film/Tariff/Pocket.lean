module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse

/-!
A tariff uniformly funded (at a fixed family)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

abbrev terminals (q : Film l K S) (D : Depot K) (c F : Face) (T : J → Terrain l y) (W : J → ℝ) :=
  fun j => q.terminal D c F (T j) (W j)

abbrev fees (a : q.Tariff D) (c F : Face) (T : J → Terrain l y) (W : J → ℝ) :=
  fun j => a.fee c F (T j) (W j)

abbrev Pocket (a : q.Tariff D) (V : UFrame J) (c F : Face) (T : J → Terrain l y) (W : J → ℝ) :=
  Lab.Venue.Purse V (terminals q D c F T W) (orth c).base (a.fees c F T W)

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
