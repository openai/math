module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Range
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Splice

/-!
# Pulse tree budget and induction specification

For single-precision delivery with gap we use a *loose* tree.
For full delivery, loose tree spliced with a *tight* tree (rational
tail). Use common induction, order m carrying up to order k ≃ m²,
paying rounding costs from slack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open Analysis.Langlands

open NumberField MT Chain
open Real hiding Angle

abbrev A : ℝ := 2^100

abbrev r (W : Web) := log W.R

structure Ample (R : ℝ) : Prop where
  big : A^4 ≤ log R
  jump : (log R)^100 ≤ R
  area : Square.area⁻¹ ≤ R
  reps (K : GField) (p : Nat.Primes) (n : ℕ) :
    Reps K p n (n * log (p:ℕ) + log R + log (rootDiscr K))

structure Plan (W : Web) (K : GField) where
  S : Desk W K
  M : ℝ
  /-- Basic precision rate. -/
  D : ℝ
  /-- Extra precision rate demanded. -/
  T : ℝ
  /-- Price surcharge allowed. -/
  N : ℝ

variable {W : Web} {K : GField}

abbrev Plan.v (p : Plan W K) := V K W.R p.M

/-- Precision rate. -/
abbrev Plan.rate (p : Plan W K) := p.D + p.T

/-- Width rate. -/
abbrev Plan.width (p : Plan W K) := p.D + A*p.v

structure Plan.OK (p : Plan W K) : Prop where
  ample : Ample W.R
  L : W.L ∈ Set.Icc 1 (r W)
  c : 0 < W.c
  armed : p.S.Armed
  source : Source W K
  pieces : 1 ≤ p.M
  cap : p.v ≤ W.R
  basic : p.D ∈ Set.Icc 1 (W.R^2)
  extra : p.T ∈ Set.Icc 0 (A*p.v)
  surcharge : p.N ∈ Set.Icc 0 ((r W)^7)

structure Node (p : Plan W K) where
  k : ℕ
  J : Band K.G
  s : ℝ
  H : ℝ

namespace Node

variable {p : Plan W K} (t : Node p)

abbrev root := √(t.k:ℝ)
abbrev u := exp t.s
abbrev gap := t.root⁻¹

/-- Slack per unit, for width and budget. Increases (slightly)
with order. -/
abbrev sl := W.R⁻¹ ^ 8 - t.gap

def prec := ⌈t.k * p.rate / W.L⌉₊
abbrev width := t.k * (p.width + t.sl)

abbrev charge := (t.k:ℝ)^2 / W.c * (p.width * t.J.cost + K.d*t.u*p.N)
abbrev reserve := K.d * (t.k:ℝ) * t.H * t.sl
abbrev budget := t.charge + t.reserve

structure Valid : Prop where
  ok : p.OK
  order : W.R^128 ≤ t.k
  clip : Clip p.S t.J t.s (1/4 + t.gap) p.M
  temp : t.H ∈ Set.Icc
    ((1/4 - t.gap)*W.R*t.k*t.u/W.c)
    (4*W.R*t.k*t.u/W.c)
  delta : W.δ ∈ Set.Icc
    (1/(W.R^10000*t.H))
    ((1+t.gap)/(W.R^10000*t.H))

def Served : Prop :=
  Train p.S t.J t.k t.H t.prec t.width t.budget

end Node

def Seeds (p : Plan W K) : Prop :=
  ∀ (t : Node p), t.Valid → (t.k:ℝ) ≤ W.R^256 → t.Served

/-- Leaf construction, loose regime. -/
def Loose : Prop :=
  ∀ {W K} [FineWeb W] (p : Plan W K), p.T = 0 → Seeds p

/-- Leaf construction, tight regime. -/
def Tight : Prop :=
  ∀ {W} [FineWeb W] (p : Plan W Q), p.S.High → p.M = 1 →
    p.T = A*p.v → p.N = (r W)^7 → (r W)^3 ≤ p.D → Seeds p

/-- Cascade induction. -/
def Grow : Prop :=
  ∀ {W K} [FineWeb W] {p : Plan W K}, Seeds p →
    ∀ (t : Node p), t.Valid → t.Served

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
