module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CappedStates
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic

/-!
# Formulas: tray and annealing

## Diluting a product over a tray of slots

*Arithmetic estimates*, "Removing one factor". `n` here is the **last index**;
number of slots is n+1.

Related: Schanuel.Pairing.Extension, pairs doubling dilution;
Schanuel.Circuit.Center, amp. `part` and one calculation adapted from
Schanuel.GHZ.Displacement, same credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Tray

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

universe u v

variable {W : Type u} [GateSystem W] {S : W → Type v} [Wires S] {X Y : W}

@[implicit_reducible] def slots (Y : W) : ℕ → W
  | 0 => Y
  | n+1 => Y ◇ slots Y n

def column (c : S Y) : (n : ℕ) → S (slots Y n)
  | 0 => c
  | n+1 => c ⊠ column c n

def part (n : ℕ) : I := ⟨((n:ℝ)+1)⁻¹, inv_nonneg.mpr (by positivity),
  inv_le_one_of_one_le₀ (by simp)⟩

def insertG (X Y Z : W) : ((X ◇ Z) ◇ Y) ⇝ (X ◇ (Y ◇ Z)) :=
  assocG ⨟ idG ⨷ swapG

variable [∀ X, MetricSpace (S X)] [∀ X, Space (S X)]

/-- Running mean. Grow slots as we go; `insertG` adds
an empty slot for the next insertion.
Tensoring in a fixed empty slot commutes with chords. -/
def mean (c : S Y) (p : S (X ◇ Y)) : (n : ℕ) → S (X ◇ slots Y n)
  | 0 => p
  | n+1 =>
    chord (run (insertG ..) (mean c p n ⊠ c))
      (run assocG (p ⊠ column c n)) (part (n+1))

/-- Exact fractions, exact distance; perturbed input costs at most its error. -/
structure Dilutes (x : S X) (y c : S Y) (n : ℕ) : Prop where
  exactMean : mean c (x ⊠ y) n = x ⊠ column (chord c y (part n)) n
  exactDist :
    dist (mean c (x ⊠ y) n) (x ⊠ column c n) = dist y c / √(n+1:ℝ)
  stable (p : S (X ◇ Y)) :
    dist (mean c p n) (x ⊠ column c n) ≤ dist p (x ⊠ y) + dist y c / √(n+1:ℝ)

/-- Coherence of growing the tray in the recursion. -/
def InsertRule (S : W → Type v) [Wires S] [∀ X, MetricSpace (S X)] [∀ X, Space (S X)] : Prop :=
  ∀ {X Y Z : W} (a b : S (X ◇ Z)) (c : S Y) (t : I),
    run (insertG ..) (chord a b t ⊠ c) =
      chord (run (insertG ..) (a ⊠ c)) (run (insertG ..) (b ⊠ c)) t

end OAI.NumberTheory.Transcendence.PeriodBounds.Tray

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Glow

open Arena OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped unitInterval

variable [Digit] {A : Arena} (G : Glow A) {X Q K Y R : Type}

/-- Reordering the three final registers. -/
def turn (Q Y R : Type) : Q × Y × R ≃ Y × Q × R :=
  let g : (Q ◇ (Y ◇ R)) ⇝ (Y ◇ (Q ◇ R)) :=
    invG assocG ⨟ swapG ⨷ idG ⨟ assocG
  g

variable [Alphabet Q] [Alphabet K] [Alphabet Y] [Alphabet R]

/-- The two chords, in split coordinates throughout. -/
def anneal (e : X ≃ Q × K) (t : I) (a h J : ℝ) (p : G X) :
    G (Q × K) :=
  chord
    (chord (run e p) (G.tile Q (a+J) ⊠ G.tile K J) t)
    (G.tile Q (h+J-a) ⊠ G.tile K J) t

/-- Two more chords. -/
def post (d : K ≃ Y × R) (t : I) (a h J : ℝ) (p : G (Q × K)) :
    G (Y × Q × R) :=
  let dish u := G.tile Q J ⊠ (G.tile Y u ⊠ G.tile R J)
  run (turn ..)
    (chord (chord (run (idG ⨷ d) p) (dish (a+J)) t) (dish (h+J-a)) t)

/-- Complete formula, targeting the output of the two grading steps
kernel next quotient, i.e., here retain K then Y. -/
def process (e : X ≃ Q × K) (d : K ≃ Y × R) (t : I) (a h J : ℝ)
    (m : ℕ) (p : G X) : G (Y × Tray.slots (Q × R) m) :=
  Tray.mean (G.tile (Q × R) J)
    (G.post d t a h J (G.anneal e t a h J p)) m

end OAI.NumberTheory.Transcendence.PeriodBounds.Glow

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Tray

variable [Digit] (X : Type) [Alphabet X]

instance (m : ℕ) : Alphabet (slots X m) := by
  induction m with
  | zero => exact ‹Alphabet X›
  | succ m ih =>
    change Alphabet (X × slots X m)
    infer_instance

lemma width_slots (m : ℕ) :
    width (slots X m) = (m + 1:ℝ) * width X := by
  induction m with
  | zero => simp [slots]
  | succ m ih =>
    change width (X × slots X m) = _
    rw [width_prod, ih, Nat.cast_succ]
    ring

lemma column_tile [Arena.Facts] {A : Arena} (G : Glow A) {J : ℝ} (hj : 0 ≤ J) (m : ℕ) :
    column (G.tile X J) m = G.tile (slots X m) J := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [column, ih]
    exact (G.tile_prod X (slots X m) hj).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.Tray
