module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Engine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.ExactAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelAPI

/-!
# Final coordination

Synopsis of the finish. On one emitter tape with icons, we have:

* generic (dry) engines, singleton-calibrated;
* local (wet) engines with comparisons: the full low response is common
  with that on thin slots at other viewing pitches.

Since icon bills let us compare pairings on thin slots, these comparisons give
enough calibration information for peeling. It yields full low calibration
for the marker argument. Read out on axis icons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open ProbabilityTheory Response Probability.Langlands.Cov
open scoped Topology

open scoped InnerProductSpace

open Delivery Filter ArithmeticIntersections
open scoped Ac

/-- Turn the marker of a reading on or off. "Off" means the pure auxiliary. -/
def key {M : Type} [Zero M] : Bool → M → M
  | true => id
  | false => fun _ => 0

def unit {n : ℕ} (i : Fin n) : VecN n := EuclideanSpace.single i (1 : ℂ)

/-- Enough auxiliaries for any dictionary of this packet. -/
def Enough (K : Packet) (n : ℕ) : Prop := K.d < n ∧ 4 ≤ n

section
variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ}

/-- Two ways to access icons.

* At any number of auxiliaries, with a specified auxiliary vector.
* Independent of dimension, with a coordinate and complex multiple.
-/
structure Keyboard (t : ETape P L) where
  ferry : Ferry t
  pad (n : ℕ) (b : Ori) (k : Bool) (x : VecN n) : Icon t
  knob (b : Ori) (k : Bool) (i : ℕ) (z : ℂ) : Icon t

namespace Keyboard

variable {t : ETape P L} (g : Keyboard t)

variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Icons recovering line tangents through a panel (one marker on a site). -/
structure Plays {e : Engine n M} {A : Type} [CompleteLattice A] [Ranked A]
    (a : e.Panel A) (ev : Icon t → Score2 A) (v : M) : Prop where
  pad (b k) {x : VecN n} : x ≠ 0 → ev (g.pad n b k x) = a.tone b (key k v) x
  knob (b k) (i : Fin n) {z : ℂ} : z ≠ 0 →
    ev (g.knob b k i z) = a.tone b (key k v) (z • unit i)

/-- Comparison for marker `v` with thin slots at this prime and window.
The apertures for comparison have `v` at their own pitch. -/
def Thin (e : Engine n M) (v : M) (p : Nat.Primes) (a d : ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (B : ℕ → Box L),
    (∀ j, (B j).mass < w j) ∧ (∀ j, (B j).band = (B 0).band) ∧
    Tendsto w atTop (𝓝 0) ∧
    ∀ j, ∃ (s : Engine n M) (h : s.Panel (Bay t (w j) (B j) p a d)),
      Rigidity.Common (e.graph .low) (s.graph .low) ∧
      g.Plays h (fun x => x.wet (w j) (B j) p a d 0) v

structure Concert (K : Packet) : Prop where
  ferry : g.ferry.Valid K.sig.good
  pad {n : ℕ} (hn : Enough K n) (b k) {x : VecN n} (hx : x ≠ 0) :
    (g.pad n b k x).Valid K.sig.good g.ferry
  knob (b k i) {z : ℂ} (hz : z ≠ 0) :
    (g.knob b k i z).Valid K.sig.good g.ferry
  dry {n : ℕ} (hn : Enough K n) (w) (B : Box L) (hw : B.mass < w) :
    ∃ (e : Engine n ℂ) (h : e.Panel (Cell t w B)),
      e.Wake 1 ∧ g.Plays h (fun x => x.dry w B) 1
  wet {n : ℕ} (hn : Enough K n) (w) (B : Box L) (p a d)
      (hw : B.mass < w) (hp : p ∈ K.sig.good) (hd : a < d) :
    ∃ (e : Engine n (K.V p)) (h : e.Panel (Bay t w B p a d)),
      (∀ j, g.Plays h (fun x => x.wet w B p a d j) (K.v p j)) ∧
      (∀ j, g.Thin e (K.v p j) p a d)

end Keyboard
end

class Coda : Prop where
  play {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    (ht : t.Valid) (hm : t.mult = 1) {K : Packet} (hK : K.Valid)
    {g : Keyboard t} (h : g.Concert K) :
    ∃ k : Kit t, k.Valid K

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
