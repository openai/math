module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Heading

/-!
# Reading tester headings from ledgers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ledger

open Supply PIT

variable {F : Face} {D ι : Type} [AddCommGroup D] [Module ℚ D]
    (L : Ledger F D ι)

@[instance_reducible]
def heading : Heading D ι where
  label := L.label
  cone := L.cone
  eff := L.eff
  live := L.live

theorem Valid.heading [Finite ι] {L : Ledger F D ι} (h : L.Valid) :
    L.heading.Valid F where
  finite := ‹_›
  zero := h.eff_zero
  add := h.eff_add
  label_add _ _ _ _ := L.label_add ..
  surj z := ⟨_, _, L.supports_width _, L.label_self z⟩
  live_of_pos := h.live_of_pos
  live_add := h.live_add
  bright p := ⟨⟨h.live_supports p, h.live_nonneg p, h.live_positive p⟩, h.live_eff p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ledger
