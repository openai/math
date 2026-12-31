module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Relief via counter prices

A real label records both width and fee in a counter.
A bill corresponds to vertical relief. Bill increments don't change the
aperture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

open AG Wall

variable {R : Roster} {S : Wall.Shape R} {τ : Type}
    {q : Annual s p O H} (r : Recipe q D)

structure Bill (r : Recipe q D) (Q : Counter S τ) where
  price : O.Prices Q
  label : ((s.F → ℝ) × D) →+ (Q.ι → ℝ)
  debit : Q.E → D

namespace Bill

variable {r} {Q : Counter S τ} [Finite τ] (b : Bill r Q)

structure Valid (h : Heading D ι) : Prop where
  tiler : b.price.Tiler
  width (u a) : b.price.width (b.label (u,a)) = r.z u a
  fee (u a) : b.price.fee (b.label (u,a)) = r.fee a
  fits {x a} : h.live x a → ∀ u, s.variety x u → b.price.Fits (b.label (u,a))
  relief (d) : b.label (0,-b.debit d) = Orchard.Prices.relief Q d
  eff (d) : h.eff (b.debit d)

/-- Protection for every physical width at the given nominal width. -/
def Safe (d : Q.E) (x : Qty) (a : D) :=
  ∀ u, s.variety x u → Orchard.Prices.Safe Q (b.label (u,a)) d

/- A step hot in fee pricing. -/
def Hot (x : Qty) (a : D) :=
  let t := b.label (s.here x,a)
  b.price.Fits t ∧ Q.H t ∈ Q.M.special.gd.positive

end Bill

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
