module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather

/-!
# Funding provider: a warm plate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]

namespace LatticeModifications.Lander.Plate

variable {g : FieldSetup F} {p : Nat.Primes} {l : g.Scope p}
variable {C : Costumer L} {S : Script}

/-- The actual service of this plate. -/
abbrev service (P : Lander.Plate l C S) : Service g L p where
  scope := l
  script := S
  film := P.film
  dials := fun w => P.actor.buttons (P.win.view w)

variable {P : Lander.Plate l C S} {q : Fuel}

lemma Warm.funded (h : P.Warm q) (dim : q.d = g.clock.totalDim) (v : Rush.tempo.Valid) :
    P.service.Funded q where
  dim := dim
  tempo := v
  scale t := (h.hearth (e := fun _ => 1) t (.of_forall fun _ => le_rfl)).fueled
  sunrise n t j w := by
    rw [← dim]
    exact h.sunrise n ⟨t, j _⟩ w

end LatticeModifications.Lander.Plate

end OAI.NumberTheory.Langlands
