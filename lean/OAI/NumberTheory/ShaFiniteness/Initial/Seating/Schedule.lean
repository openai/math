module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Room
public import OAI.NumberTheory.ShaFiniteness.Initial.Play

/-!
# Booking a play with seating
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Setup

open OAI.NumberTheory.RankCircuits Square NSA NumberField
set_option synthInstance.maxSize 4096

variable (u : Setup) (d : OAI.NumberTheory.RankCircuits.Square.Dock u.params) (h : d.station.Seated)

@[internal] def order (p : Nat.Primes) : fixed (FinEmb u.d.K p) ⟶ᵢ (nf u.d).fin (std p) :=
  ★(fun v => v)

include h

lemma allocation (p : Nat.Primes) : ∃ P, d.station.Seats (std p) _ (u.order p) P :=
  h _ (u.has p) _ _ (by unfold order; standardize; exact Function.bijective_id)

def house : Venue u.d.K d.station.curve where
  has := u.has
  panels p := (u.allocation d h p).choose.panels
  red a p v U := by
    have card : Fintype.card (FinEmb u.d.K p) = Module.finrank ℚ u.d.K := by
      simp [FinEmb, Embeddings.card]
    rw [← card]
    exact Venue.room (u.has p) (u.allocation d h p).choose_spec a U v

def book (hist : History d.station.toTrial) : Play where
  toSetup := u
  dock := d
  history := hist
  venue := u.house d h
  match_mask p v _ _ hs hm := by
    have eq : fin u.d p v = u.order p ★(v) := by
      unfold fin order
      standardize; rfl
    rw [eq]
    exact (u.allocation d h p).choose_spec.masks hs hm v

end OAI.NumberTheory.ShaFiniteness.Init.Setup
