module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Scheduled moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

namespace Team

variable {I D : Type} {M : Machine I} {s : Station I}
    {n : ℕ} {fee : Entry I D} {Y : Fin n → I → Tokens} {E : Battery M}

/-- Scheduled tuple gives a team as soon as it's plain. -/
lemma scheduled (tr : ∀ A, RoleSpare s.U A → s.trim A)
    (h : Schedule.SetUp s fee Y E)
    (p : ∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain) :
    Team s fee.width Y where
  allowed := h.usage.toAllowed
  trim := tr _ h.usage.spare.roleSpare
  disj := h.disj
  plain := p
  width j := h.approaches.congr ((h.pay j).mono fun _ e => e.symm)

end Team

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
