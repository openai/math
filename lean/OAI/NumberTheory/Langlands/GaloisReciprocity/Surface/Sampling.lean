module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Activation
public import OAI.NumberTheory.Langlands.FinLaw.Basic

/-!
# Scored activation by sampling

Interface for P8 §72.8 (see `Sampling`).

Here we don't take a limit to a canonical surface response. We select
an actual sample which is good simultaneously for the surface support
problem and (optionally) the lens support problem at a target. To use
several targets one can reselect; stability from the surface supports
gives nearby surface outputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

variable {K : Sky} {S : Static} (F : Surface K S)

/-- Output flag in range [-M,M] (M positive), for activation at a cut. -/
def out {A : Alphabet} {L : Shape K} (M : ℝ) (x : (F.slot L).Cut A) : F.board.Flag A :=
  (F.resp x).scale (2*M) + Score2.constant (-M)

/-- An activation plan of radius M: in each of several groups independently
sample a shape and a flag according to a finite law. -/
structure Plan (A : Alphabet) where
  side : Side
  /-- Radius. -/
  M : ℝ
  /-- Groups. -/
  ι : Type
  [fin : Fintype ι]
  /-- Mass in each group. -/
  m : ι → ℝ
  /-- States in each group. -/
  Ω : ι → Type
  law : ∀ i, FinLaw (Ω i)
  cell : ∀ i, Ω i → Shape K
  input : ∀ i (a : Ω i), (F.slot (cell i a)).Flag A
  /-- Upper bound on average cut fee (over levels −M to M). -/
  rent : ∀ i, Ω i → ℝ

attribute [instance] Plan.fin

variable {F} {A : Alphabet}

namespace Plan

variable (P : F.Plan A)

/-- Total mass. -/
def c : ℝ := ∑ i, P.m i

/-- Expected mass at opposite ranking. -/
def d : ℝ := ∑ i, (P.law i).expect fun a => (P.cell i a).otherMass

/-- Budget for fuel. -/
def budget : ℝ := (∑ i, (P.law i).expect (P.rent i)) + 2 * P.c * P.d

/-- Conditions for surface activation, with error-control parameter δ. -/
structure Valid (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  radius : 0 < P.M
  mass_pos : 0 < P.c
  small (i) : P.m i ≤ δ^4 * P.c
  side (i a) : (P.cell i a).side = P.side
  reg (i a) : (P.cell i a).Regular
  mass (i a) : (P.cell i a).mass = P.m i
  apart {i j} (h : i ≠ j) (a b) : (P.cell i a).Apart (P.cell j b)
  range (i a) : (P.input i a).InRange (-P.M) P.M
  toll (i a) : (F.fee (P.cell i a)).toll P.M (P.input i a) ≤ ↑(2*P.M * P.rent i a : ℝ)

variable {κ : Type} [Fintype κ]

/-- Conditions to target a slot by lenses.
The left and right clauses measure the two marginals (the right only
in selection mean); we test on cuts directly rather than TV. -/
structure Target (δ : ℝ) (X : Shape K) (D : κ → Shot) : Prop where
  pos : 0 < X.mass
  side : X.side = P.side.flip
  reg : X.Regular
  short : X.Short
  short_cell (i a) : (P.cell i a).Short
  apart (i a) : (P.cell i a).Apart X
  spray : Shot.Spray D K
  small : X.otherMass ≤ δ^4 * P.c
  energy : X.energy ≤ δ^4 * P.c * X.mass
  budget : P.budget ≤ δ^4 * P.c * X.mass
  left (i a) {B} (x : (F.slot (P.cell i a)).Cut B) :
    |(∑ j, (D j).area (P.cell i a) X * rk ((F.left (D j) (P.cell i a) X).cut x)) -
      P.m i * X.mass * rk x| ≤ δ^4 * P.m i * X.mass
  right {B} (x : (F.slot X).Cut B) :
    |(∑ i, (P.law i).expect fun a =>
        ∑ j, (D j).area (P.cell i a) X * rk ((F.right (D j) (P.cell i a) X).cut x)) -
      P.c * X.mass * rk x| ≤ δ^4 * P.c * X.mass

/-- The activating slot for a selection of states. -/
def shape (a : ∀ i, P.Ω i) : Shape K := P.side.join fun i => P.cell i (a i)

/-- A sample. -/
structure Draw where
  pick : ∀ i, P.Ω i
  cut : (F.slot (P.shape pick)).Cut A

/-- Pairing objective against an extended surface test. -/
def boardPair {B} (p : Port A B) (Z : F.board.Flag B) : ℝ :=
  ∑ i, (P.m i / P.c) * (P.law i).expect fun a =>
    ((F.slot (P.cell i a)).run p (P.input i a)).pair ((F.reduce (P.cell i a)).flag Z)

/-- Pairing objective against an extended lens test. -/
def lensPair (X : Shape K) (D : κ → Shot) {B} (p : Port A B)
    (Z : (F.slot X).Flag B) : ℝ :=
  ∑ i, (P.law i).expect fun a =>
    ∑ j, ((D j).area (P.cell i a) X / (P.c * X.mass)) *
      ((F.left (D j) (P.cell i a) X).flag ((F.slot (P.cell i a)).run p (P.input i a))).pair
        ((F.right (D j) (P.cell i a) X).flag Z)

/-- Support inequalities for a variational problem as in `boardPair` or
`lensPair`, with penalty λ times a fee. -/
structure Support (δ M lam : ℝ) {W : Screen S} (fee : Fee W)
    (obj : ∀ {B}, Port A B → W.Flag B → ℝ) (Y : W.Flag A) : Prop where
  test {B} (p : Port A B) (Z : W.Flag B) (N : ℝ) (hn : 0 < N) (hz : Z.InRange (-N) N) :
    (↑(obj p Z) : EReal) ≤ ↑((W.run p Y).pair Z) + ↑lam * fee.pay Z +
      ↑(1000 * δ * M * N : ℝ)
  self : (↑(Y.pair Y) : EReal) + ↑lam * fee.pay Y ≤
    ↑(obj (.refl A) Y) + ↑(1000 * δ * M * M : ℝ)

namespace Draw

variable {P} (d : P.Draw)

abbrev source : Shape K := P.shape d.pick

/-- Surface output of a draw. -/
def y : F.board.Flag A := F.out P.M d.cut

/-- Reduction to any slot. -/
def atSlot (X : Shape K) : (F.slot X).Flag A := (F.reduce X).flag d.y

/-- Successful draw for surface objective. -/
structure Good (δ factor : ℝ) : Prop where
  active : d.source.Active
  mass : d.source.mass = P.c
  mem (i) : d.pick i ∈ (P.law i).support
  partition : d.source.Partition (fun i => P.cell i (d.pick i))
  level (i) : ∃ t ∈ Set.Ioc (-P.M) P.M,
    (F.proj partition i).cut d.cut = (P.input i (d.pick i)).ge t
  fuel : F.fuel d.cut ≤ ↑(factor * P.budget : ℝ)
  range : d.y.InRange (-P.M) P.M
  support : Support δ P.M (2*P.M / P.c) (F.cost P.side) P.boardPair d.y

/-- Also succeeds on a lens objective. -/
def Hit (δ : ℝ) (X : Shape K) (D : κ → Shot) : Prop :=
  Support δ P.M (2*P.M / (P.c * X.mass)) (F.fee X) (P.lensPair X D) (d.atSlot X)

end Draw

end Plan

variable (F)

/-- The sampling theorem. -/
structure Sampling : Prop where
  board {A : Alphabet} (P : F.Plan A) (δ : ℝ) (h : P.Valid δ) :
    ∃ d : P.Draw, d.Good δ (1 + δ)
  lens {A : Alphabet} (P : F.Plan A) (δ : ℝ) (h : P.Valid δ)
      {κ : Type} [Fintype κ] (X : Shape K) (D : κ → Shot)
      (h' : P.Target δ X D) :
    ∃ d : P.Draw, d.Good δ (1 + δ) ∧ d.Hit δ X D
  /-- A pair of surface successes with coupled choices (factor 3 for fuel). -/
  both {A : Alphabet} (P : F.Plan A) (δ : ℝ) (h : P.Valid δ)
      (g : ∀ i, Equiv.Perm (P.Ω i))
      (hg : ∀ i a, P.law i (g i a) = P.law i a) :
    ∃ d d' : P.Draw, d.Good δ 3 ∧ d'.Good δ 3 ∧
      ∀ i, d'.pick i = g i (d.pick i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
