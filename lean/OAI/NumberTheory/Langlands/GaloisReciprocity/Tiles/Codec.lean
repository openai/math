module

public import OAI.NumberTheory.Langlands.SurfacePort
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs

/-!
# Frame codec

Combinatorial input to the tile frame estimate. The low reading
leaves open one coarse axis. The high reading sees one fine axis.
The codec describes what each becomes in the two gradings used
in the proof:

* after grading by coarse temperature: a tier reading, plus
  (on the low side) the entire fine tier;
* after further digit temperature grading: modeled by the
  corresponding axis (all but that axis on the low side).

Compare Paper 8, tiles: frame estimate. Change: redundancy
and panel permutation; avoids needing very precise resolution
on the angular side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

/-- Word in the reading register; may be mounted in a larger alphabet.
`amp` is the reference temperature (e.g. inverse square root of
coarse-side entropy per axis).
Optional bonus field treated as coarse (for an asymmetric last comparison). -/
structure Drum (A : Alphabet) where
  coarse : Alphabet
  fine : Alphabet
  bonus : Alphabet
  mount : Port ((coarse.prod fine).prod bonus) A
  amp : ℝ

variable {A C F T X : Alphabet}

/-- `x` reads some coarse letters `t`, plus a full fine load
(possibly recoded conditional on the coarsest data). -/
structure Packed (x : Port X A) (c : Port C A) (t : Port T C) : Prop where
  reads {u v : A} : x.get u = x.get v → t.get (c.get u) = t.get (c.get v)
  full {u v : A} : x.get u = x.get v → c.get u = c.get v → u = v
  size : Nat.card X * Nat.card C = Nat.card T * Nat.card A

/-- Conditional on the coarse letters, `x` is equivalent to `t`. -/
structure ViaFine (x : Port X (C.prod F)) (t : Port T F) : Prop where
  fiber (c : C) (u v : F) : x.get (c,u) = x.get (c,v) ↔ t.get u = t.get v
  size : Nat.card X = Nat.card T

/-- How many copies of full-word cooling participate in the frame. -/
def copies (q : ℕ) : Side → ℕ
  | .low => q
  | .high => 1

namespace Drum

variable (D : Drum A)

/-- Two basic tiers. -/
abbrev core := D.coarse.prod D.fine
/-- All coarse data. -/
abbrev baseTier := D.coarse.prod D.bonus
/-- Everything (not counting mounting spectators). -/
abbrev body := D.core.prod D.bonus

abbrev root : Port D.baseTier D.body :=
  Port.prod (.left ..) (.refl _)

/-- Which basic tier varies. -/
def tier : Side → Alphabet
  | .low => D.coarse
  | .high => D.fine

/-- Uniform size condition for a core reading alphabet. -/
def Size (q : ℕ) (s : Side) (X : Alphabet) : Prop :=
  Nat.card X ^ q * Nat.card D.coarse = Nat.card D.core ^ copies q s

/-- Tier read-out for a core reading. -/
def Divides (x : Port X D.core) : (s : Side) → Port T (D.tier s) → Prop
  | .low, t => Packed x (.left ..) t
  | .high, t => ViaFine x t

end Drum

/-- A digit panel with axes indexed by the frame modes. -/
structure Panel where
  n : ℕ
  digit : Alphabet
  /-- Rear redundancy letters that accompany the varying tier. -/
  rear : Alphabet

namespace Panel

variable (P : Panel)

abbrev cells (J : Type) := Fin P.n → J → P.digit

variable {J : Type}

/-- Axes kept in each mode. -/
def needed (s : Side) (j : J) : J → Prop :=
  match s with
  | .low => (· ≠ j)
  | .high => (· = j)

/-- Read selected axes. -/
def project (s : Side) (j : J) (u : P.cells J) :
    P.cells {i // needed s j i} :=
  fun k i => u k i.1

/-- A panel permutation which doesn't affect any prefix-closed partition. -/
def Triangle (g : Equiv.Perm (P.cells J)) : Prop :=
  ∀ (p : Fin P.n → J → Prop), (∀ k i, p k i → ∀ l, l < k → ∀ j, p l j) →
    ∀ x y, ((∀ k i, p k i → g x k i = g y k i) ↔ (∀ k i, p k i → x k i = y k i))

/-- Approximate recoding on a tier, straightening the reading plus a fresh
reading. Recoding `E` must be common across the frame, but the fresh reading
and triangle permutation need not. `err` is an entropy bound in nats,
to be multiplied by squared temperature in the frame estimate. -/
def Straight (s : Side) (j : J) (E : A × P.rear ≃ P.cells J) (t : Port T A) (err : ℝ) :
    Prop :=
  ∃ (U : Alphabet) (z : A → Port U P.rear) (g : Equiv.Perm (P.cells J))
    (_ : AddCommGroup T) (_ : AddCommGroup U)
    (f : P.cells {i // needed s j i} → T × U),
    P.Triangle g ∧
    Nat.card T * Nat.card U = Nat.card (P.cells {i // needed s j i}) ∧
    (FinLaw.unif (A × P.rear)).entropy
        (fun x => (t.get x.1, (z x.1).get x.2) - f (P.project s j (g (E x)))) ≤ err

end Panel

/-- Straightness certificate for one core reading in mode `j`. -/
def Drum.Code (D : Drum A) (P : Panel) (s : Side) {J : Type} (j : J)
    (E : D.tier s × P.rear ≃ P.cells J) (x : Port X D.core) (err : ℝ) : Prop :=
  ∃ (T : Alphabet) (t : Port T (D.tier s)),
    D.Divides x s t ∧ P.Straight s j E t err

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
