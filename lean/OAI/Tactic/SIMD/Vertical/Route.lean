module

public import OAI.Tactic.SIMD.Vertical.Splat
public import OAI.Tactic.SIMD.Vertical.Resize

/-!
# Vertical SIMD routing

Semantics of partial maps and permutations on lanes, for kernel-checked
gathers. Each `Route` only promises *some* uniform partial map (independent
of lane width and values); clients can check a key column to pin down the
semantics needed in a concrete gather.
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

structure Route (m n : Nat) where
  run (w x : Nat) : Nat
  spec (i : Nat) (hi : i < n) :
    (∀ w x, lane n w (run w x) i = 0) ∨
    ∃ j, j < m ∧ ∀ w x, lane n w (run w x) i = lane m w x j

namespace Route

def trans {m n p : Nat} (a : Route m n) (b : Route n p) : Route m p where
  run w x := b.run w (a.run w x)
  spec i hi := by
    rcases b.spec i hi with e|⟨j, hj, e⟩
    · exact .inl (fun w x => e w _)
    rcases a.spec j hj with f|⟨k, hk, f⟩
    · exact .inl (fun w x => (e w _).trans (f w x))
    exact .inr ⟨k, hk, fun w x => (e w _).trans (f w x)⟩

def id (n : Nat) : Route n n :=
  ⟨fun _ x => x, fun i hi => .inr ⟨i, hi, fun _ _ => rfl⟩⟩

def zero (m n : Nat) : Route m n :=
  ⟨fun _ _ => 0, fun _ _ => .inl (fun _ _ => lane_zero)⟩

def resize (m n : Nat) : Route m n where
  run := Vertical.resize m n
  spec i hi := by
    simp only [lane_resize hi]
    split
    next h => exact .inr ⟨i, h, fun _ _ => rfl⟩
    next => exact .inl (fun _ _ => rfl)

end Route

/-- A permutation on lanes with both directions. `src` looks up the
source lane of a forward output; `dst` is its inverse. -/
structure Permutation (n : Nat) where
  fwd (w x : Nat) : Nat
  rev (w x : Nat) : Nat
  src : Nat → Nat
  dst : Nat → Nat
  src_lt {i} (hi : i < n) : src i < n
  dst_lt {i} (hi : i < n) : dst i < n
  dst_src {i} (hi : i < n) : dst (src i) = i
  src_dst {i} (hi : i < n) : src (dst i) = i
  lane_fwd {w x i} (hi : i < n) : lane n w (fwd w x) i = lane n w x (src i)
  lane_rev {w x i} (hi : i < n) : lane n w (rev w x) i = lane n w x (dst i)

namespace Permutation

def id (n : Nat) : Permutation n where
  fwd _ x := x
  rev _ x := x
  src i := i
  dst i := i
  src_lt hi := hi
  dst_lt hi := hi
  dst_src _ := rfl
  src_dst _ := rfl
  lane_fwd _ := rfl
  lane_rev _ := rfl

def trans {n : Nat} (a b : Permutation n) : Permutation n where
  fwd w x := b.fwd w (a.fwd w x)
  rev w x := a.rev w (b.rev w x)
  src i := a.src (b.src i)
  dst i := b.dst (a.dst i)
  src_lt hi := a.src_lt (b.src_lt hi)
  dst_lt hi := b.dst_lt (a.dst_lt hi)
  dst_src hi := by rw [a.dst_src (b.src_lt hi), b.dst_src hi]
  src_dst hi := by rw [b.src_dst (a.dst_lt hi), a.src_dst hi]
  lane_fwd hi := by rw [b.lane_fwd hi, a.lane_fwd (b.src_lt hi)]
  lane_rev hi := by rw [a.lane_rev hi, b.lane_rev (a.dst_lt hi)]

def symm {n : Nat} (a : Permutation n) : Permutation n where
  fwd := a.rev
  rev := a.fwd
  src := a.dst
  dst := a.src
  src_lt := a.dst_lt
  dst_lt := a.src_lt
  dst_src := a.src_dst
  src_dst := a.dst_src
  lane_fwd := a.lane_rev
  lane_rev := a.lane_fwd

def route {n : Nat} (a : Permutation n) : Route n n where
  run := a.fwd
  spec _ hi := .inr ⟨_, a.src_lt hi, fun _ _ => a.lane_fwd hi⟩

end Permutation

end OAI.Tactic.SIMD.Vertical
