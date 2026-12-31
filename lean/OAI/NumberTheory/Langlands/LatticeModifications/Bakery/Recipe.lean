module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterOffice

/-!
# Turning annual wages into PIT pay criteria

At ordinary widths in the evaluation zone, prices are annual coupons;
all live labels are covered, with full room for coupons.

We don't prescribe the exact live zone, or the path of change in
annual widths as the yaw changes: via the aperture variable of the
annual, real widths seen there may mix physical widths and yaw.
Fees depend on yaw only.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

/-- Duplex recipe. -/
structure Recipe (q : Annual s p O H) (D : Type) [AddCommGroup D] where
  aperture : D →+ H
  fee : D →+ O.Fee
  zone : Qty → D → Prop

namespace Recipe

variable {q : Annual s p O H} (r : Recipe q D)

def due (a : D) : Bool → O.Fee
  | false => r.fee a
  | true => addC (r.fee a) q.W

def duo : Duplex p D where
  zone := r.zone
  cut a k := q.plate (r.aperture a) (r.due a k)

def z (u : s.F → ℝ) (a : D) := q.shape (u,r.aperture a)

def office {v : Viewer M} {q : Annual s v.lamp O H} (r : Recipe q D) :
    Office M D := ⟨v,r.duo⟩

structure Valid (h : Heading D ι) : Prop where
  white {x a} : r.zone x a → s.F.White x
  valid {x a} : r.zone x a → O.Valid (r.fee a)
  wide {x a} : r.zone x a → ∀ u, s.variety x u → q.Zone u (r.aperture a)
  live {x a} : h.live x a → r.zone x a ∧
    ∀ u, s.variety x u → O.Live (r.z u a) (r.fee a)
  relief {d} : h.eff d → r.aperture d = 0 ∧ 0 ≤ r.fee d

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
