module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Jog.QuakeJog

/-!
# Horizontal movements of terrain
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {v w : ℕ → S.QuakeShape}

namespace FieldSetup.Jog

def shift (p : Nat.Primes) (i : S.Leg) (a b : S.clock.Color) : Prop :=
  ∀ k, b k = a k - if k.fst = Sum.inl i then Real.log (p : ℝ) else 0

def Color (J : S.Jog) (p : Nat.Primes)
    (s : Bool) (a : S.clock.Color) (r : Bool) (b : S.clock.Color) : Prop :=
  match J with
  | .still => s = r ∧ a = b
  | .cross s' r' => s = s' ∧ r = r' ∧ a = b
  | .cw s' r' i => s = s' ∧ r = r' ∧ shift p i a b
  | .ccw s' r' i => s = s' ∧ r = r' ∧ shift p i b a

structure Runs (J : S.Jog) (f : Face) (t : Terrain l v) (u : Terrain l w) (j : ℕ) : Prop where
  links : J.Links (t.venue.quake j) (u.venue.quake j)
  color (c) : c ∈ f → c.1 = j → J.Color p (t.side c) (t.colors c) (u.side c) (u.colors c)

end FieldSetup.Jog

structure Terrain.Hashes {h : Venue l v} {k : Venue l w} {Z : Finset ℕ}
    (J : ℕ → S.Jog) (x : h.Pose Z) (y : k.Pose Z) : Prop where
  pair (j : Z) : (J j).Rel (x.pair j) (y.pair j)
  offset : x.offset = y.offset

end OAI.NumberTheory.Langlands.LatticeModifications
