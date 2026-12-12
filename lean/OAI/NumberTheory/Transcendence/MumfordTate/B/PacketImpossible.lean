module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketCancellation
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Spec

/-!
# Impossibility of rich packets

Interface axiomatics for the contradiction in §B. All the data visible to
the station argument are specified here. Arithmetic of the covers, including
the path interpretation of their labels and the source of the vertical
evaluations, has been hidden.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves L Deep Filter

variable {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable [Fintype F] [DecidableEq F]

/-- A single test packet good for both archimedean regimes, with vertical
cost `c`. -/
structure Packet {C : Core T F} {p : ℕ} [Fact p.Prime] (W : Warp T U)
    (flavor : Flavor p C.line) (bad : Set ℕ) (H : ℝ) (k w : ℕ)
    (c : ℕ) (N : ℝ) {m l : ℕ} [NeZero l]
    (t : Tag C p m) (g : Cloud p l t.A (F ⊕ U)) : Prop where
  fair : t.Fair H
  model (q : Nat.Primes) : q.val ∉ bad → MumfordTate.F.GoodModel C.toBase t.A q.val
  good : t.Good W k N
  terminal : t.Terminal W H k w N
  cancels : t.Cancels W g c
  traces : g.Traces c
  bounds : g.Fair m c
  flavored : flavor m c l t.A _ g

/-- Availability: `k` arbitrarily large, then choose terminal width, length.
The growth `H` is fixed before choosing `k`, the vertical cost before
letting the level `m` grow. -/
def Packets (C : Core T F) (p : ℕ) [Fact p.Prime] (W : Warp T U)
    (flavor : Flavor p C.line) : Prop :=
  ∃ (bad : Set ℕ) (H : ℝ), bad.Finite ∧ 2 ≤ H ∧
  ∃ᶠ k : ℕ in atTop,
    ∀ (w l : ℕ) [NeZero l],
    ∃ c : ℕ, 1 ≤ c ∧ ∀ N : ℝ, 0 < N →
    ∃ᶠ m : ℕ in atTop,
      ∃ (t : Tag C p m) (g : Cloud p l t.A (F ⊕ U)), Packet W flavor bad H k w c N t g

/-- Station impossibility node. -/
class PacketImpossible : Prop where
  spec {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
      [Fintype F] [DecidableEq F]
      (C : Core T F) (p : ℕ) [Fact p.Prime] (W : Warp T U)
      (flavor : Flavor p C.line) :
    Decaying p C →
    Fintype.card T = Fintype.card U + 2 →
    0 < W.r →
    Vertical p C.toBase flavor →
    ¬Packets C p W flavor

end OAI.NumberTheory.Transcendence.MumfordTate.B
