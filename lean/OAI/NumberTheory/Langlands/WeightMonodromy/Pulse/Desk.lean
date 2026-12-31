module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Segment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Activation
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Certification

/-!
# The slot desk

The local metadata needed at every site for pulse construction on
a given label field K, and hypotheses on jet laws and availability
of markers. This vocabulary keeps pulse construction agnostic of
how the transfer fees are paid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField Real

structure Desk (W : Web) (K : GField) where
  s (i : W.Lab) : Slots (W.B i).geo K
  p (i : W.Lab) : Nat.Primes
  σ (i : W.Lab) : K →+* Cp (p i)

/-- Surcharge for purchasing a marker of temperature h on an
interval [a,b), literal of logarithmic size w. -/
def toll (W : Web) (K : GField) (a b h w : ℝ) :=
  (1 + 2 * W.δ * h) *
    ((w + 100 * (log W.R + log (rootDiscr K) + (b-a))
      + 10^7 * log (4 / min 1 (b-a))) * (exp b - exp a)) / W.c

namespace Desk

variable {W : Web} {K : GField}

def Many (S : Desk W K) : Prop := ∀ i, Slots.Uncolored K (S.σ i)

def Allows (S : Desk W K) (J : Band K.G) : Prop :=
  S.Many ∨ OneLabel J

abbrev ramp (S : Desk W K) (J : Band K.G) (k : ℕ) (h : ℝ) : Target W K :=
  fun i => (S.s i).ramp J Set.univ k h

abbrev box (S : Desk W K) (J : Band K.G) (k : ℕ) (h : ℝ) : Target W K :=
  fun i => (S.s i).box J Set.univ k h

/-- Basic slot laws at every site, with sharper precision at the anchor. -/
structure Ready (S : Desk W K) : Prop where
  active (i) : Slots.Active (W.B i) (S.s i) (S.σ i)
  zoomFits : (S.s W.z).FitsAll W.p
  zoomPrime : S.p W.z = W.p
  small (i) : ((S.p i : ℕ) : ℝ) ≤ W.R
  zoomClear : Slots.Uncolored K (S.σ W.z)

/-- Availability of short-single-label markers. -/
def Tickets (S : Desk W K) : Prop :=
  ∀ (g : K.G) (a b h w : ℝ), a < b → b-a ≤ 1/2 → 0 ≤ h → 0 ≤ w →
    Quote (S.box (.one g a b) 1 h) w (toll W K a b h w)

/-- Availability of rational broad markers with width an integer
multiple of the anchor period. -/
def WideTickets (S : Desk W ⊥) : Prop :=
  ∀ (a b h w : ℝ), a < b → (∃ n : ℕ, b-a = n * W.L) → 0 ≤ h → 0 ≤ w →
    Quote (S.box (.Ico a b) 1 h) w (toll W ⊥ a b h w)

structure Armed (S : Desk W K) : Prop extends Ready S where
  tickets : Tickets S

structure High (S : Desk W ⊥) : Prop extends Armed S where
  wide : WideTickets S
  optics (i) : Slots.High (W.B i) (S.s i)

/-- Use rational readings by postcomposing along additive maps. -/
def Covers (S : Desk W ⊥) (D : Desk W K) : Prop :=
  ∀ i (f : 𝓞 (⊥ : GField) →+ 𝓞 K) (a b k h),
    (D.box (.Ico a b) k h i).pull f ≤ S.box (.Ico a b) k h i

end Desk
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
