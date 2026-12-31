module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Broadcast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary

/-!
# Physical signal laws used in the chamber

`Press` is an almost exact commutator; the other tests only need
list-entropy statements. `Bridge` compares two consecutive blocks
with identical phase modulo the marker period. Using **the same**
marker stack will be convenient both for calculating the aperture
pairing and for the actual return.

Displacements run positive from low to high. The row block at pitch
`j` goes towards lower frequencies; its entry `i` uses `j-i`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

structure Player (m : Modem E) (g : Geo) (s : Scale) where
  book : Songbook m g
  gear : m.Console s

namespace Player

open Channel
open scoped BigOperators

variable {m : Modem E} {g : Geo} {s : Scale} (f : Player m g s)

def row (i : g.Addr) (y : m.Hidden s) := f.gear.row (f.book.a i) y
def col (i : g.Addr) (z : m.Mark s) := f.gear.col (f.book.b i) z

def Press (S : Set Nat.Primes) : Prop :=
  ∀ {L H}, s.Low L → s.High H →
    ∀ (w : Crossing g), Crossing.OK S L H w →
      ∃ c : m.Mark s, ∀ z : m.Mark s,
        (𝔼 y, failure (f.row w.low (y + f.col w.high z) =
          f.row w.low y + c * z)) ≤ exp (-(s.M^82))

abbrev Beats (n : ℕ) := Fin n × Bool
def tick {n} (i : Beats n) := 2 + i.1.val

structure Recall (n : ℕ) (S : Set Nat.Primes) : Prop where
  row {b} (h : s.Mid b) (r : Forum g) (hr : r.Valid s .low b) (hp : r.p ∈ S) :
    ∃ x : Beats n → m.Mark s, (∀ j, x j = 0 ∨ IsUnit (x j)) ∧
      ∀ i, Few (sharp.cost s) (fun y =>
        f.row (r.addr 0 i) y - ∑ j, x j * f.row (r.addr (tick j) i) y)
  col {b} (h : s.Mid b) (r : Forum g) (hr : r.Valid s .high b) (hp : r.p ∈ S) :
    ∃ x : Beats n → m.Mark s, (∀ j, x j = 0 ∨ IsUnit (x j)) ∧
      ∀ i, Few (broad.cost s) (fun z =>
        f.col (r.addr 0 i) z - ∑ j, f.col (r.addr (tick j) i) (x j * z))

def Interaction (S : Set Nat.Primes) (c : Nat.Primes → ℤ → m.R) : Prop :=
  ∀ (p), p ∈ S → logPrime p ≤ s.M → ∀ {b}, s.Mid b →
    ∀ (i : ℤ), |(i : ℝ)| ≤ s.M →
      ∃ x : m.Mark s, (m.pack s).red x = c p i ∧
        ∀ τ : Ray g, TrueAt p b.band τ →
          Few (broad.cost s) (fun t : m.Hidden s × m.Mark s =>
            f.row (τ i) (t.1 + f.col (τ 0) t.2) - (f.row (τ i) t.1 + x*t.2))

def Bridge (n : ℕ) (S : Set Nat.Primes) : Prop :=
  ∀ (p), p ∈ S → logPrime p ≤ s.M → ∀ {b}, s.Mid b →
    ∀ (i j : ℤ), |(i:ℝ)| ≤ s.M^72 → |(j:ℝ)| ≤ s.M^72 →
      (m.period n : ℤ) ∣ j-i →
        ∃ v : (Matrix (Fin n) (Fin n) (m.Mark s))ˣ,
          (m.pack s).red.mapMatrix v.val = 1 ∧
          ∀ τ : Ray g, TrueAt p b.band τ →
            ∀ l, Few (broad.cost s) (fun y =>
              f.row (τ (i-l.val)) y -
                ∑ h, v.val l h * f.row (τ (j-h.val)) y)

structure Valid (n : ℕ) (S : Set Nat.Primes) (c : Nat.Primes → ℤ → m.R) : Prop where
  sound : f.book.Sound s
  live : m.Live s f.gear
  press : f.Press S
  recall : f.Recall n S
  bridge : f.Bridge n S
  interact : f.Interaction S c

end Player

class Playback : Prop where
  play {E : Type} [Field E] [NumberField E] {m : Modem E} {n : ℕ}
      {S : Set Nat.Primes} (P : m.Kit n S)
      {I : Type} {U : UFrame I} (s : Frame U) {g : I → Geo}
      (b : ∀ i, Broadcast m (g i)) :
    0 < n → (∀ᶠ i in U.f, (b i).OK P (s i)) →
    ∃ k : m.Fleet s, ∀ᶠ i in U.f,
      (Player.mk (b i).toSongbook (k i)).Valid n S P.c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
