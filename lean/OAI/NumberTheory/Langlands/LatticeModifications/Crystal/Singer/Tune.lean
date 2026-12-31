module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Calibration interface

Sites carry pitch profiles `p`, one per slot, anticipating the tails of
the terminal tag filtrations. The lattice ranks of aggregate fees are
recorded in a Tune.

Each score increment admits a bill at the sites. For each slot, charge
the cheapest pitch interval of that width, with geometry tilt.

The price per-slot dimension index is `d`; the slot set `S` is finite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped BigOperators Classical
open Filter

variable {S : Type} [Fintype S]

/-- A pitch. Values at nonnegative gaps are used. -/
structure Pitch where
  atGap : ℝ → ℝ
  anti : Antitone atGap
  nonneg (g) : 0 ≤ atGap g
  le_one (g) : atGap g ≤ 1

def levy (d : ℕ) (g : ℝ) : ℝ := d.factorial / g ^ d

def weight (d : ℕ) (s : S → ℝ) : ℝ := ∏ k, levy d (s k)

def decay (s : S → ℝ) : ℝ := ∏ k, Real.exp (-s k)

/-- Tilt, per slot. -/
def Pitch.tilt (p : Pitch) (d : ℕ) (δ g : ℝ) :=
  levy d g * (Real.exp g * (p.atGap g - p.atGap (g + δ)))

/-- Cheapest pitch interval among allowed gaps. -/
def Pitch.cheap (p : Pitch) (d : ℕ) (δ : ℝ) (G : Finset ℝ) (hG : G.Nonempty) :=
  G.inf' hG (p.tilt d δ)

/-- Rank of calls at a set of scores. Coordinatewise larger scores
call smaller cuts. -/
structure Tune (S : Type) [Fintype S] where
  price : Finset (S → ℝ) → ℝ
  empty : price ∅ = 0
  mono {u v} : u ⊆ v → price u ≤ price v
  prunes {u v : Finset (S → ℝ)} : (∀ s ∈ u, ∃ t ∈ v, t ≤ s) → price u ≤ price v
  cover {u v : Finset (S → ℝ)} : (∀ s ∈ u, ∃ t ∈ v, t ≤ s) →
    price u ≤ ∑ t ∈ v, price {t}

/-- Increment at score s after scores P. -/
def Tune.raise (t : Tune S) (P : Finset (S → ℝ)) (s : S → ℝ) :=
  t.price (insert s P) - t.price P

def Tune.volume (t : Tune S) := t.price {0}

def Tune.fully (t : Tune S) :=
  ∀ s, 0 ≤ s → t.price {s} = t.volume * decay s

def Tune.below (r t : Tune S) :=
  (∀ P, r.price P ≤ t.price P) ∧ (∀ P s, r.raise P s ≤ t.raise P s)

universe u
variable {I : Type u}

/-- One-sided asymptotic comparison. -/
def Fits (U : UFrame I) (f g : I → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, f i ≤ g i + ε

variable {L : I → Type} [∀ i, Fintype (L i)]

def bill (d : ℕ) (p : (i : I) → L i → S → Pitch)
    (δ : ℝ) (G : Finset ℝ) (hG : G.Nonempty) (i : I) :=
  𝔼 l : L i, ∏ k : S, (p i l k).cheap d δ G hG

/-- Tremolo. The law of aggregate score increments at a finite collection
of gaps. At score s we bill slotwise the cheapest tilted gap layer.
Only positive scores and gaps are used. -/
structure Tremolo (U : UFrame I) (d : ℕ)
    (t : Tune S) (p : (i : I) → L i → S → Pitch) : Prop where
  volume : t.fully
  billed
    {δ : ℝ} (hd : 0 < δ) (G : Finset ℝ) (hG : G.Nonempty)
    (hg : ∀ g ∈ G, 0 < g) {P : Finset (S → ℝ)} (hp : ∀ s ∈ P, 0 ≤ s)
    {s} (hs : 0 ≤ s) (hs' : ∀ k, Function.update s k (s k + δ) ∈ P) :
    Fits U (fun _ => t.raise P s) (fun i => decay s * bill d p δ G hG i)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
