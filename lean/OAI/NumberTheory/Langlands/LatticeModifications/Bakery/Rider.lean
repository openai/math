module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger

/-!
# Horizontal movements

A rider certifies that a width + yaw step can be played for a fee
in an annual recipe, via a tuple of word increments.
Allows non-native steps on an orchard road.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

variable {n : ℕ}

/-- Plain tuples for walking. -/
structure Team (s : Station I) (w : Qty) (Y : Fin n → I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F (full Y)
  trim : s.trim (full Y)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))
  plain : ∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain
  width : ∀ j, HasWidth s.U s.F (Y j) w

namespace Recipe

variable {q : Annual s p O H} (r : Recipe q D)

/-- Voucher rider for non-native or native steps. The step is uniform
on all axes (same road and price, not necessarily same multiplier). -/
structure Rider {ρ : Type} {P : Orchard ρ} (R : P.Road O) (e : P.Note)
    (w : Qty) (b : D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Prop where
  valid : P.Sound
  road : R.Mixable
  ample : P.dim < n
  live : P.Live e.x e.a
  width : R.w e.x = r.z (s.here w) b
  fee : R.pull e.a = r.fee b
  raises : r.duo.Raises w b
  play : ∃ x : ∀ j, Button M (Y j), Plays s f x ∧
    ∀ j, q.Voucher (x j) R (r.aperture b) e.x e.a

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
