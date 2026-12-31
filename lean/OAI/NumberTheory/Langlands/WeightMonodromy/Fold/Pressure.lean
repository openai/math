module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Price
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Endpoint pressure API

Input pressure bound (to come from the long pulse construction and
ultralimits). We query at two targets (allow repeats). At a fixed
positive weight, make the references very tall. Pressure yields a
`Responds` with a bound `Pays` (and also a more precise prefix bound).
Work in rank units. For main predicate see `Pumps` and `Ground`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Real

variable {V : Type} {n : V → ℝ} {R : AR n} {X : R.C}

/-- Prefix area of a linear ramp of mass m and height T (0 ≤ s ≤ T). -/
def area (m T s : ℝ) := m * (s - s ^ 2 / (2 * T))

variable (R)

/-- Variable-threshold HN objective, with arbitrary charge. -/
def bill (b : Sb (R.gen X) → ℝ) (t : ℝ) (U : Sb (R.gen X)) : EReal :=
  R.d X U + ↑(b U - t * rk U)

def Best (b : Sb (R.gen X) → ℝ) (Q : Score (Sb (R.gen X))) : Prop :=
  ∀ t U, bill R b t U ≤ bill R b t (Q.ge t)

/-- Charge from two local references, total weight c. -/
def localBill {v : Bool → V} {H : ℝ} (y : (i : Bool) → Sb (R.win (v i) X 0 H)) (c : ℝ)
    (U : Sb (R.gen X)) : ℝ :=
  ∑ i, c / 2 * rk (y i ⊓ R.sp (v i) U 0 H)

variable {R}

/-- Clipped-and-restricted score length. -/
def draw {L : Type*} [CompleteLattice L] [Ranked L] (Q : Score L) (A : L) (s : ℝ) :=
  ∫ t in (0 : ℝ)..s, rk (Q.ge t ⊓ A)

/-- Local-reference geometry. -/
structure Built {C : Ac} [Abel C] [Measured C] {W : Win C} (z : Win.Track W)
    (m : ℝ) {H : ℝ} (y : Sb (W 0 H)) : Prop where
  le : y ≤ z 0 H
  area {t} : 0 ≤ t → t ≤ H → (len C).sb ((W.ch 0 t 0 H).pull y) = area m H t

/-- The score responds optimally (HN) to two local ramps. -/
def Responds {v : Bool → V} (z : (i : Bool) → Win.Track (R.win (v i) X)) (m T c : ℝ)
    (Q : Score (Sb (R.gen X))) : Prop :=
  ∃ y : (i : Bool) → Sb (R.win (v i) X 0 (T / c)),
    (∀ i, Built (z i) m (y i)) ∧ Best R (localBill R y c) Q

/-- Area inequality with error E (use A=⊤ for the full pressure). -/
def Pays {L : Type*} [CompleteLattice L] [Ranked L] (m T : ℝ) (Q : Score L) (A : L)
    (E : ℝ) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → s ≤ T → draw Q A s ≤ area m T s + E

variable {d : Desk R} {K : GField} {p : Nat.Primes}

/-- Specialized A, on some short window at v, is contained in a digit prefix of width W.
(So its cooled indicator is in that prefix at arbitrary temperatures.) -/
def Short (v : V) {D : ℝ} (A : Sb (R.gen (d.tile K p D))) (W : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ R.sp v A 0 h ≤ R.sp v (d.digit K p D p W) 0 h

/-- Parameters of a pressure query. -/
structure Query (K : GField) where
  D : ℝ
  w : ℝ
  J : Band K.G
  s : ℝ
  M : ℝ
  X : ℝ

namespace Query

variable (q : Query K)

def u := exp q.s
def x := q.J.profile q.w
def v := log q.X + log (NumberField.rootDiscr K) + log q.M
def T := q.X * q.w * q.u
def slack := area q.x.mass q.T q.T / q.X ^ 10000

/-- Full error. -/
def full (C : ℝ) :=
  q.w ^ 2 * (q.D / q.w * q.J.cost +
    C * K.d * q.u * (q.v + log q.X ^ 8)) + q.slack

/-- Prefix error. -/
def fine :=
  q.w ^ 2 * (q.D / q.w * q.J.cost + K.d * q.u / q.X ^ 2) + q.slack

variable (Cs : (v : V) → Canvas d K p v)

/-- Rectangles in the query. -/
def rect (v : Bool → V) (i : Bool) : Win.Track (R.win (v i) (d.tile K p q.D)) :=
  (Cs (v i)).rect q.D q.x

/-- Conditions to request pressure at v false = anchor, v true arbitrary. -/
structure Ready (v : Bool → V) (B : ℝ) : Prop where
  pos : 0 < q.w
  short : q.J ≤ Band.Ico (q.s - 1 / 8) q.s
  count : 1 ≤ q.M
  pieces : q.J.PiecesLE q.M
  one : v true = v false ∨ ∃ g, ∀ ⦃s l⦄, (s, l) ∈ q.J → l = g
  fit (i) : (Cs (v i)).phase.cost q.x ≤ q.D
  wide (i) : q.w * (Cs (v i)).phase.L ≤ q.D
  large : 2 ≤ q.X
  above : B ≤ q.X
  prime (i) : exp (Cs (v i)).phase.L ≤ q.X
  budget : q.v ≤ q.X
  width : q.D / q.w < q.X

/-- Prefix may be used with its finer bound. -/
structure Margin (C L W : ℝ) : Prop where
  wide : q.w * L ≤ W
  space : W + C * q.w * q.v < q.D

structure PaysAll (a : V) (C : ℝ) (Q : Score (Sb (R.gen (d.tile K p q.D)))) : Prop where
  full : Pays q.x.mass q.T Q ⊤ (q.full C)
  fine {W : ℝ} (hm : q.Margin C (Cs a).phase.L W)
    {A} (ha : Short (d := d) (K := K) (p := p) a A W) : Pays q.x.mass q.T Q A q.fine

/-- Raising just the height parameter. -/
def tune (X : ℝ) : Query K := { q with X }

end Query

/--
Pressure hypothesis with absolute constant C and threshold B.
Ask at heights growing geometrically (we use ratio 512).
Also reports a movement bound from energy deficit and contraction,
stated on cuts. Compare the old cut at level s to the new cut at
level 64s, i.e. at 1/8 the relative level.
-/
def Pumps (Cs : (v : V) → Canvas d K p v) (a : V) (C B : ℝ) : Prop :=
  ∀ (q : Query K) (v : Bool → V), v false = a → ∀ X : ℕ → ℝ,
    (∀ j, (q.tune (X j)).Ready Cs v B) →
    (∀ j, (q.tune (X (j+1))).T = 512 * (q.tune (X j)).T) →
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ → Score (Sb (R.gen (d.tile K p q.D))),
      (∀ j, Responds (q.rect Cs v) q.x.mass (q.tune (X j)).T c (Q j) ∧
        (q.tune (X j)).PaysAll Cs a C (Q j)) ∧
      ∀ j s, 0 ≤ s →
        (448 * s)^2 * gap ((Q j).ge s) ((Q (j+1)).ge (64*s)) ≤
          1022 * (q.tune (X (j+1))).T * (q.tune (X (j+1))).full C

/-- Background laws, with a chosen unramified anchor. -/
structure Ground (s : R.Stationary) (Cs : (v : V) → Canvas d K p v) (a : V) : Prop where
  flat : R.Flat
  desk : d.Law
  canvas (v) : (Cs v).Law s
  phase : (Cs a).phase.Valid
  unram : (Cs a).phase.e = 1
  period : (Cs a).phase.L = log (p : ℕ)
  low {D W : ℝ} (hw : 0 < W) (hd : W ≤ D) (z : StepProfile K.G)
    (hp : ∀ r, (Cs a).phase.peak z r * (Cs a).phase.L < W) :
    ∃ h : ℝ, 0 < h ∧ (Cs a).rect D z 0 h ≤ R.sp a (d.digit K p D p W) 0 h

/-- Interpolation theorem from pressure. -/
class API : Prop where
  interpolates (C B : ℝ) (hc : 1 ≤ C) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
      {d : Desk R} {K : GField} {p : Nat.Primes}
      {Cs : (v : V) → Canvas d K p v} {a},
      Ground s Cs a → Pumps Cs a C B →
        ∃ i : Ink d K p, i.Good Cs ∧ i.Proxy c ∧ i.Leakage c (Cs a).phase

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
