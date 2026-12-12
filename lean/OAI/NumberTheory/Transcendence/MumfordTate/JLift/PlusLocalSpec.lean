module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Spec

/-!
# Local transfer for JLift threshold upgrade

An existing lift satisfying semistability is automatically crystalline when
the downstairs faithful representation is crystalline (for central covers).
We use also inertia uniqueness and descent across unramified extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Deep Groups Matrix Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}

structure TransferAt (c : Cover G) (p : Nat.Primes) : Prop where
  crystal {H : Subgroup (GQp p)} (o : IsOpen (H : Set (GQp p)))
    (s : H →* GL (Fin c.m) ℚ_[p]) (mem : ∀ g, s g ∈ c.H.pts ℚ_[p]) :
    PeriodProperty c.H (BS p) s →
    BTrivial (BC p) (c.q ∘ s) →
    PeriodProperty c.H (BC p) s
  unique {H : Subgroup (GQp p)} (o : IsOpen (H : Set (GQp p)))
    (s t : H →* GL (Fin c.m) ℚ_[p])
    (mem : ∀ g, s g ∈ c.H.pts ℚ_[p]) (mem' : ∀ g, t g ∈ c.H.pts ℚ_[p])
    (ct : Continuous s) (ct' : Continuous t)
    (same : ∀ g, c.q (s g) = c.q (t g)) :
    BTrivial (BS p) s → BTrivial (BS p) t →
    ∀ g : H, g.val ∈ inertia p → s g = t g

  descend {U H : Subgroup (GQp p)} (o : IsOpen (U : Set (GQp p)))
    (le : U ≤ H) (iner : H ⊓ inertia p ≤ U)
    (s : H →* GL (Fin c.m) ℚ_[p]) (mem : ∀ g, s g ∈ c.H.pts ℚ_[p]) :
    PeriodProperty c.H (BS p) (s ∘ Subgroup.inclusion le) →
    PeriodProperty c.H (BS p) s

def Transfer : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {G : Model n} (c : Cover G) (b : ℕ),
    c.GenericGood → c.Spread b →
    ∀ p, TransferAt c p

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
