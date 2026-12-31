module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BandLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ghost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Pressure engine for tiles

A recipe is an array of inputs (typically, pixelwise Gaussians) in
uniform time bands on one side. The response lives on the board.
`Engine` packages the pressure laws in a convenient form, including
the disposal of input-approximation and sampling errors.

* `Bench` = good band, on budget
* `Cheap` = manageable input
* `Recipe.Ready` = manageable source array
* `Fast` = comparison across a big gap
* `Steam` = board laws
* `Steam.send` = leading pressure inequality

At each group there are two *different* bands. Besides mode, sample
also which of these bands to use. A hack from the relay lemma in
Paper 8 lets one compare the board output's restrictions on **all**
the bands (even though the underlying estimates are restricted to
disjoint activations and targets).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse Real
open scoped BigOperators

/-- A pressure surface, with cutoff `threshold` for uniform band estimates. -/
structure Mill where
  K : Sky
  D : District K
  S : Static
  F : Surface K S
  threshold : ℝ

namespace Mill

structure Works (L : Mill) : Prop where
  sound : L.F.Sound
  sampling : L.F.Sampling
  law : Band.Law L.threshold L.D L.F

abbrev slot (L : Mill) (s : Side) (b : Band) := L.F.slot (b.shape L.D s)

abbrev fee (L : Mill) (s : Side) (b : Band) := L.F.fee (b.shape L.D s)

end Mill

/-! ### Recipes -/

/-- Input table with bands, coin and modes. -/
structure Recipe (L : Mill) (A : Alphabet) where
  side : Side
  /-- mass of each band -/
  m : ℝ
  groups : Type
  [fin : Fintype groups]
  [ne : Nonempty groups]
  modes : Type
  [mfin : Fintype modes]
  [mne : Nonempty modes]
  band : groups × Bool → Band
  x : ∀ i : (groups × Bool) × modes, (L.slot side (band i.1)).Flag A

namespace Recipe

attribute [instance] fin ne mfin mne

variable {L : Mill} {A : Alphabet} (r : Recipe L A)

abbrev row := r.groups × Bool

abbrev cell := r.row × r.modes

abbrev slot (i : r.row) := L.slot r.side (r.band i)

def N : ℝ := Fintype.card r.groups

def mass : ℝ := r.N * r.m

structure Good : Prop where
  disj : Pairwise fun i j => Disjoint (r.band i).times (r.band j).times
  mass : ∀ i, (r.band i).m = r.m

abbrev restrict (i : r.row) := L.F.reduce ((r.band i).shape L.D r.side)

/-- Board objective. -/
def board {B : Alphabet} (p : Port A B) (z : L.F.board.Flag B) : ℝ :=
  𝔼 i : r.cell, pairing ((r.slot i.1).run p (r.x i)) ((r.restrict i.1).flag z)

end Recipe

def hit {L : Mill} {X Y : Shape L.K} {A : Alphabet} (d : Shot)
    (x : (L.F.slot X).Flag A) (y : (L.F.slot Y).Flag A) : ℝ :=
  pairing ((L.F.left d X Y).flag x) ((L.F.right d X Y).flag y)

/-- Full comparison from band b to c, normalized to unit mass. -/
def pool {L : Mill} {s t : Side} {b c : Band} {A : Alphabet}
    (P : Finset Nat.Primes) (x : (L.slot s b).Flag A) (y : (L.slot t c).Flag A) : ℝ :=
  ∑ p : P,
    (shot s p).area (b.shape L.D s) (c.shape L.D t) / (b.m * c.m) * hit (shot s p) x y

def Recipe.send {L : Mill} {A B : Alphabet} {c : Band} {t : Side}
    (r : Recipe L A) (P : Finset Nat.Primes) (p : Port A B)
    (y : (L.slot t c).Flag B) : ℝ :=
  𝔼 i : r.cell, pool P ((r.slot i.1).run p (r.x i)) y

/-- Answers indexed by alphabet and recipe. -/
abbrev Bot (L : Mill) := ∀ {A : Alphabet}, Recipe L A → L.F.board.Flag A

/-! ### Rate hypotheses -/

variable [Scope] [Clock]

/-- Raw sampling range. -/
def cap [Tick] : ℝ := max 1 (grep rate)

lemma cap_ge [Tick] : 1 ≤ cap := le_max_left ..

lemma glim_cap : glim cap = rate := by
  have h : 1 ≤ rate := rich.one_lt.le
  conv_rhs => rw [← glim_grep rate]
  rw [← glim_grep rate] at h
  pulse [h] with h
  exact max_eq_right h

variable (L : ∀ [Tick], Mill) {A B : ∀ [Tick], Alphabet}

/-- Suitable band. -/
structure Bench (s : ∀ [Tick], Side) (b : ∀ [Tick], Band) : Prop where
  good : Often b.Good
  width : Moderate rate (glim b.w⁻¹)
  reg : Often (b.shape L.D s).Regular
  energy : Moderate rate (glim ((b.shape L.D s).energy / b.vol s))

/-- Suitable comparison (symmetrically). -/
structure Fast (s t : ∀ [Tick], Side) (b c : ∀ [Tick], Band)
    (P : ∀ [Tick], Finset Nat.Primes) : Prop where
  opp : Often (s.flip = t)
  left : Negligible fuel (glim (b.other s / c.m))
  right : Negligible fuel (glim (c.other t / b.m))
  threshold : Often (L.threshold ≤ Band.gap s b c)
  covers : Often (Covers L.K P (Band.gap s b c))

variable {L} {s t : ∀ [Tick], Side} {b c : ∀ [Tick], Band}

/-- Cost at most a moderate multiple of den. -/
def Costs (scale : HR) (den : ∀ [Tick], ℝ) (x : ∀ [Tick], EReal) : Prop :=
  ∃ C : ∀ [Tick], ℝ, Moderate scale (glim C) ∧ Often (x ≤ ↑(C * den : ℝ))

section

variable {S : ∀ [Tick], Static} {R : ∀ [Tick], Rack} {X : ∀ [Tick], Screen S}

/-- Fits in one block of sampling range. -/
def Fits (x : ∀ [Tick], R.Flag A) : Prop :=
  Often (x.InRange (-cap) cap)

def Serves (scale : HR) (den : ∀ [Tick], ℝ) (f : ∀ [Tick], Fee X) (x : ∀ [Tick], X.Flag A) : Prop :=
  ∃ y : ∀ [Tick], X.Flag A, Hazy x y ∧ Fits y ∧ Costs scale den (f.toll cap y)

/-- Forward-light cost property for testing a support. -/
def Free (den : ∀ [Tick], ℝ) (f : ∀ [Tick], Fee X) (x : ∀ [Tick], X.Flag A) : Prop :=
  ∃ y : ∀ [Tick], X.Flag A, Hazy x y ∧ Fits y ∧
    ∃ ε : ∀ [Tick], ℝ, ink ε = 0 ∧ Often (f.toll cap y ≤ ↑(ε * den / cap : ℝ))

end

/-- Manageable input (can be cheapened). -/
structure Cheap (x : ∀ [Tick], (L.slot s b).Flag A) : Prop where
  tame : Tame x
  serves : Serves rate (b.vol s) (L.fee s b) x

structure Recipe.Ready (r : ∀ [Tick], Recipe L A) : Prop where
  good : Often r.Good
  many : rate^20 ≤ glim r.N
  size : Moderate rate (glim r.N)
  bench (i : ∀ [Tick], r.row) : Bench L r.side (r.band i)
  cheap (i : ∀ [Tick], r.cell) : Cheap (r.x i)

/-! ### Engine -/

section

/-- Largest nominal mass of a recipe band, in opposite ranking. -/
def Recipe.crest {L : Mill} {A : Alphabet} (r : Recipe L A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (r.band i).other r.side

/-- Budget for low/high transmission with distinguished first band b
on the recipe's own side. -/
def Recipe.tank {L : Mill} {A : Alphabet} (r : Recipe L A) (b : Band) : ℝ :=
  (b.m + r.m) * (b.other r.side + r.crest)

abbrev Mill.atBand (L : Mill) (s : Side) (b : Band) := L.F.reduce (b.shape L.D s)

/-- Total squared mismatch of restrictions along a spray. -/
def friction {L : Mill} {A : Alphabet} (X Y : Shape L.K)
    {ι : Type} [Fintype ι] (D : ι → Shot) (z : L.F.board.Flag A) : ℝ :=
  ∑ i, (D i).area X Y *
    dist ((L.F.left (D i) X Y).flag ((L.F.reduce X).flag z))
      ((L.F.right (D i) X Y).flag ((L.F.reduce Y).flag z)) ^ 2

variable (r : ∀ [Tick], Recipe L A) (z : ∀ [Tick], L.F.board.Flag A)

structure Steam : Prop where
  tame : Tame z
  fits : Fits z
  fee : Costs base (r.mass / cap) ((L.F.cost r.side).pay z)
  cross : Costs fuel r.crest ((L.F.cost r.side.flip).pay z)
  self : dot z z ≤ ink (r.board (.refl A) z)
  test {B : ∀ [Tick], Alphabet} (p : ∀ [Tick], Port A B) (w : ∀ [Tick], L.F.board.Flag B) :
    Tame w → Free r.mass (L.F.cost r.side) w →
    ink (r.board p w) ≤ dot (L.F.board.run p z) w
  /-- Variational inequality on an arbitrary bounded test, including change in penalty. -/
  slack {B : ∀ [Tick], Alphabet} (p : ∀ [Tick], Port A B) (w : ∀ [Tick], L.F.board.Flag B)
    (hw : Tame w) (hb : Often (w.InRange (-(2*cap)) (2*cap)))
    (δ : ∀ [Tick], ℝ)
    (hp : Often ((L.F.cost r.side).pay w ≤ (L.F.cost r.side).pay z + ↑δ)) :
    ink (r.board p w) - ink (r.board (.refl A) z) ≤
      dot (L.F.board.run p z) w - dot z z + ink (2*cap / r.mass * δ)
  port {B : ∀ [Tick], Alphabet} (p q : ∀ [Tick], Port A B)
    (h : ∀ i : ∀ [Tick], r.cell,
      Hazy ((r.slot i.1).run p (r.x i)) ((r.slot i.1).run q (r.x i))) :
    Hazy (L.F.board.run p z) (L.F.board.run q z)
  send {B : ∀ [Tick], Alphabet} (p : ∀ [Tick], Port A B)
    {t : ∀ [Tick], Side} {c : ∀ [Tick], Band}
    (hc : Bench L t c)
    (P : ∀ [Tick], Finset Nat.Primes)
    (h : ∀ i : ∀ [Tick], r.row, Fast L r.side t (r.band i) c P)
    {y : ∀ [Tick], (L.slot t c).Flag B} (hy : Cheap y) :
    ink (r.send P p y) ≤ dot ((L.atBand t c).flag (L.F.board.run p z)) y
  mismatch {t : ∀ [Tick], Side} {b c : ∀ [Tick], Band}
    (hb : Bench L r.side b) (hc : Bench L t c)
    (h : Often (∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times b.times))
    (g : Often (∀ i, Disjoint (r.band i).times c.times))
    {ι : ∀ [Tick], Type} [∀ [Tick], Fintype ι] (D : ∀ [Tick], ι → Shot)
    (spray : Often (Shot.Spray D L.K)) :
    ∃ z' : ∀ [Tick], L.F.board.Flag A, Hazy z z' ∧ Fits z' ∧
      Costs fuel (r.tank b) ((L.fee r.side b).toll cap ((L.atBand r.side b).flag z')) ∧
      Moderate fuel (glim (friction (b.shape L.D r.side) (c.shape L.D t) D z' / r.tank b))

end

/-- Pressure engine. -/
structure Engine (bot : ∀ [Tick], Bot L) : Prop where
  works : Often L.Works
  answers {A : ∀ [Tick], Alphabet} {r : ∀ [Tick], Recipe L A} (h : Recipe.Ready r) :
    Steam r (bot r)

/-- The engine theorem. -/
def Pressure : Prop :=
  ∀ [Scope] [Clock] (L : ∀ [Tick], Mill), Often L.Works → ∃ bot : ∀ [Tick], Bot L, Engine bot

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
