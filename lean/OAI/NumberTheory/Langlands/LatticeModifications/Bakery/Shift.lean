module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

/-!
# Paying annual shifts

The sun is a scalar; to use it to license relief in the interpretation
of a tester, shift all prices by it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

variable {v : Viewer M}

/-- A sun pays a shift in an aperture. -/
structure Shift (q : Annual s v.lamp O H) (h : H)
    (c : Sun M) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  le {A m} : q.Post h A m → ∀ a, O.Valid a →
    Annual.Goesν s A m (c.image v (q.plate h a)) (q.plate h (addC a t))
  ge {A m} : q.Post h A m → ∀ a, O.Valid a →
    Annual.Goesν s A m (q.plate h a ⊓ c.preimage v (q.plate h (addC (addC a q.W) t)))
      (q.plate h (addC a q.W))

namespace Recipe

variable {q : Annual s v.lamp O H} (r : Recipe q D)

/-- A vertical fee paid by a scalar; also issue kill if requested. -/
structure Beam (c : Sun M) (d : D) (t : ℝ) (kill : Bool) : Prop where
  fee : r.fee d = fun _ => t
  aperture : r.aperture d = 0
  raises : r.duo.Raises 0 d
  shift {x a} : r.zone x a → Shift q (r.aperture a) c t
  kill : kill = true → q.W ≤ t

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
