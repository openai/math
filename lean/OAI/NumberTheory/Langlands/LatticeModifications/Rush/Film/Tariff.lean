module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Dues

/-!
Terminal fee tariff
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

structure Tariff (q : Film l K S) (D : Depot K) where
  fee {y : _} (c F : Face) (t : Terrain l y) (w : ℝ) :
    (q.terminal D c F t w).C.Obj → ℂ

def Tariff.collect (a : q.Tariff D) (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) :
    (D.hub x c i).C.Obj → ℂ :=
  q.dues D c F T W k i (fun j => a.fee c F (T j) (W j))

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
