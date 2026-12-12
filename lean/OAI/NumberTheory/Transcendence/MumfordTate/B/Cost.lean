module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Interpolation
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Whole

/-!
# Cost-interface in the packet argument

Rank budget in raw dimension units. Uniform exponent H independent
of the packet degree k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves L Deep Filter

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U]
  (P : Plan T F U)

namespace Plan

def pool (k m idle : ℕ) : ℝ :=
  (idle * (m:ℝ)) * P.cost * k ^ (2 * (Fintype.card T + Fintype.card F))

variable {C : Core T F} {p k m : ℕ} [Fact p.Prime]

/-- Packet with ε length depth, terminal grid fence. -/
abbrev Trial (flavor : Flavor p C.line) (bad : Set ℕ) (H : ℝ)
    (k : ℕ) [NeZero (P.depth k)] (c : ℕ) (N : ℝ)
    (tag : Tag C p m)
    (g : Cloud p (P.depth k) tag.A (F ⊕ U)) :=
  Packet P.W flavor bad H k (P.fence k) c N tag g

variable {Sh : Type} [Fintype Sh] [DecidableEq Sh]
  (k : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)

/-- Raw program for supply. -/
abbrev raws :=
  P.supply k tag.b (tag.mark.stat fr 0)

def Budgeted (tape : Tape ℂ) (ρ H : ℝ) : Prop :=
  ∀ idle : ℕ, tag.A.deg = idle*k →
    ∃ d pr du, RCost.Bounds fr tape m P.len ρ (H*m) (P.pool k m idle)
      (P.raws k tag fr) d pr du

end Plan

class HeightEstimate : Prop where
  estimate {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
      [Fintype U] [DecidableEq U]
      (C : Core T F) (p : ℕ) [Fact p.Prime]
      (P : Plan T F U)
      (hd : Fintype.card T = Fintype.card U + 2)
      (flavor : Flavor p C.line)
      (decays : Decaying p C) (vertical : Vertical p C.toBase flavor)
      (bad : Set ℕ) (hbad : bad.Finite)
      (G : ℝ) (hG : 2 ≤ G) (tape : Tape ℂ) (ht : ∀ i, 0 < tape.size i)
      (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ (k : ℕ) [NeZero (P.depth k)], 0 < k → ∀ c : ℕ, 1 ≤ c →
      ∀ᶠ m : ℕ in atTop, ∀ N tag g,
        P.Trial (C := C) (m := m) flavor bad G k c N tag g →
        ∀ (Sh : Type) [Fintype Sh] [DecidableEq Sh] (fr : tag.A.Frame Sh) e X,
          Whole tag.mark fr e X →
          P.Budgeted k tag fr tape ρ H

end OAI.NumberTheory.Transcendence.MumfordTate.B
