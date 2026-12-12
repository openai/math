module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates

/-!
# Products for K diagrams

For *Arithmetic estimates* §10.1. At a given `k`, any finite type of slots for seeds
or anchors, and arbitrary additive relabeling for the seeds. Products
independent of any order on the slots; cf. `OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle`.
The color set `B` of available blocks and their wire index types `I` will be
finite and fixed throughout. `R` gives the Puiseux
coordinate choices (grips) allowed per block, at each band width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] {B : Type}

/-- A specification of a seed or anchor with output label group `X`. -/
inductive Feed (I : B → Type) (R : B → ℕ → Type) (X : Type) [AddCommGroup X]
  | anchor (hot : Bool)
  | seed (b : B) (r : Region) (g : R b r.len) (e : (I b × Bool → Word r) ≃+ X)

/-- Semantics for all the seed blocks on any band.
Will be evaluated after geometric choices. -/
abbrev BlockStates (I : B → Type) (R : B → ℕ → Type) (A : Arena) :=
  ∀ (b : B) (r : Region), R b r.len → A (I b × Bool → Word r)

variable {I : B → Type} {R : B → ℕ → Type} {X : Type} [AddCommGroup X]

def Feed.color : Feed I R X → B ⊕ Bool
  | .anchor h => .inr h
  | .seed b .. => .inl b

/-- The bound on the band length of the seed wire if applicable. -/
def Feed.Fits (N : ℕ) (k : ℝ) : Feed I R X → Prop
  | .anchor _ => True
  | .seed _ r _ _ => r.len ≤ N * Real.log k

variable {A : Arena} [Alphabet X]

/-- Evaluation, with caps to be proved using seed estimates. -/
def Feed.emit (T : ℝ) (song : BlockStates I R A) : Feed I R X → A X
  | .anchor h => A.anchor X (if h then T else 0)
  | .seed b r g e => run e.toEquiv (song b r g)

/-- Products of arbitrarily many factors. -/
structure Sources (I : B → Type) (R : B → ℕ → Type) where
  J : Type
  [fin : Finite J]
  X : J → Type
  [grp : ∀ j, AddCommGroup (X j)]
  [alpha : ∀ j, Alphabet (X j)]
  feed (j : J) : Feed I R (X j)

namespace Sources

attribute [instance] fin grp alpha

abbrev Z (s : Sources I R) := ∀ j, s.X j

def emit (T : ℝ) (song : BlockStates I R A) (s : Sources I R) : A s.Z :=
  packPi fun j => (s.feed j).emit T song

/-- All size bounds but generator rank. The bound on seed band lengths
is on each factor, not a single bound on their sum; likewise log cardinality. -/
structure Small (N : ℕ) (k : ℝ) (s : Sources I R) : Prop where
  card : Nat.card s.J ≤ N
  width (j : s.J) : width (s.X j) ≤ N * Real.log k
  fits (j : s.J) : (s.feed j).Fits N k

theorem Small.mono {N M : ℕ} {k : ℝ} {s : Sources I R} (h : s.Small N k)
    (hk : 1 ≤ k) (hNM : N ≤ M) : s.Small M k := by
  have L := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hNM)
    (Real.log_nonneg hk)
  refine ⟨h.card.trans hNM, fun j => (h.width j).trans L, fun j => ?_⟩
  have hj := h.fits j
  generalize s.feed j = f at *
  cases f with
  | anchor => trivial
  | seed => exact le_trans hj L

theorem caps_emit [Facts] {T : ℝ} (hT : 0 ≤ T) {song : BlockStates I R A}
    (hsong : ∀ b r g, Caps 0 T (song b r g)) (s : Sources I R) :
    Caps 0 T (s.emit T song) := by
  apply Caps.packPi hT
  intro j
  cases s.feed j with
  | anchor h =>
    simp only [Feed.emit]
    apply caps_anchor <;> split <;> simp [hT]
  | seed b r g e =>
    exact (hsong b r g).run e

end Sources
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
