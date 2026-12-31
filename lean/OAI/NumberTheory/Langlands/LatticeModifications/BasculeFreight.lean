module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grille
public import OAI.NumberTheory.Langlands.BUP.Wakes
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale

/-!
# Travellers from home reach homes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Rush Lander
open ArithmeticShtukas Mountain

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {S : Script}
local notation "D" => bareDepot K Seal.Mode.direct

/-- The direct image in a finale shot takes each home to a family in the
corresponding homes, up to iso in the BUP. -/
def Rush.Film.Freights (q : Film l K S) : Prop :=
  ∀ ⦃I J : Type⦄ ⦃U : UFrame I⦄ ⦃V : UFrame J⦄
    ⦃R : Theme I⦄ ⦃x : Years K R⦄ ⦃b : U.Branch (stage V)⦄
    ⦃y e d n c F⦄ ⦃T : J → Terrain l y⦄ ⦃w : J → ℝ⦄
    ⦃k : Shift x b (q.finalYears w)⦄ ⦃i r⦄,
    q.Shot e d n c F T w k i r →
    ∀ ⦃a : Beam c⦄ ⦃s X⦄, X ∈ a.home x U i.data s →
      (q.collection D V c F T w).bup.Wakes
        (fun j => q.home F (T j) (w j) a s)
        ((q.direct D c F T w k i).obj X)

end OAI.NumberTheory.Langlands.LatticeModifications
