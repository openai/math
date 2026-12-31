module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Price
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.Cluster
public import OAI.NumberTheory.Langlands.RankedRamp
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Local contacts for interpolation

Further jet properties of a `Canvas`, used in passing to linear packets.

Conventions: widths, heights and costs in total interpolation units.
`x.cost` integrates with exponential weight and counting measure on labels,
whereas `C.phase.cost x` is the folded width cost to test against the tile width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Real

/-- A single-label atomic slot, left endpoint, span and order. -/
def atom {G : Type*} (g : G) (s l w : ℝ) : StepProfile G :=
  (Band.one g s (s + l)).profile w

/-- Local prefix-matching: at fractions differing by `u`, dominance
through depth `u*T`. -/
def Match {L : ℝ → ℝ → Type*} [∀ a b, LE (L a b)]
    (x y : ℝ → ∀ a b, L a b) (T : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
    ∀ a b, b - a ≤ (t - s) * T → x s a b ≤ y t a b ∧ y s a b ≤ x t a b

variable {V : Type} {n : V → ℝ} {R : AR n}
variable {d : Desk R} {K : GField} {p : Nat.Primes} {v : V}

namespace Ink

variable (i : Ink d K p)

def stroke (D : ℝ) (x : StepProfile K.G) (t : ℝ) : Sb (R.gen (d.tile K p D)) :=
  i.mark D (x.scale t)

def cue (D : ℝ) (x : StepProfile K.G) : Score (Sb (R.gen (d.tile K p D))) :=
  Score.ramp (i.stroke D x)

end Ink

namespace Canvas

variable (C : Canvas d K p v)

/-- Jet contacts and separations at the rational prime `q`. -/
structure Contact (q : Nat.Primes) : Prop where
  apart {D x y} (h : C.phase.Apart x y) (hfit : C.phase.cost (x ⊔ y) ≤ D) (a b) :
    C.rect D x a b ⊓ C.rect D y a b = ⊥
  away {D D' δ} (h : Desk.Cut D D' δ) (hq : δ q = 0)
      {x} (hx : C.phase.cost x ≤ D') (a b) :
    (((R.win v).map (d.proj K p D D' δ)).seg a b).push (C.rect D x a b) =
      C.rect D' x a b
  digit {D l b x} (hb : 0 ≤ b) (hf : C.phase.Full b x) (hl : x.Above l)
      (hx : C.phase.cost x ≤ D) :
    let w := b * (C.phase.L / C.phase.e)
    Match (fun s => C.rect D (x.scale s)) (fun s => R.sp v (d.digit K p D q (s * w)))
      (w * exp l)
  cluster {D l j b c x y} (h : C.phase.Cluster l j b c x y)
      (hx : C.phase.cost x ≤ D) (hy : C.phase.cost y ≤ D) :
    Match (fun s => C.rect D (x.scale s)) (fun s => C.rect D (y.scale s))
      (b * c * exp l)
  deficit {D l j b c x y} (h : C.phase.Cluster l j b c x y)
      (he : C.phase.Exact j c x y)
      (hx : C.phase.cost x ≤ D) (hy : C.phase.cost y ≤ D)
      {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a z) :
    rk (C.rect D (x.scale t) a z ⊓ C.rect D (y.scale (1 - t)) a z) ≤
      t * (1 - t) * (b * c * x.cost)

end Canvas

/-!
## Coarse proxies

Shared extension of the pricing interface for packets, allowing parameters
from a smaller field.
-/

/-- Proxy estimate for a band pulled from a smaller field. The complexity
and root discriminant bounds apply over the smaller field. -/
def Ink.CoarseProxy (i : Ink d K p) (c : ℝ) : Prop :=
  ∀ (F : GField) (h : F ≤ K) D w (J : Band F.G) s r m, Ink.Params p c D w J s r m →
    let J' := J.comap (GField.res h)
    ∃ U : Sb (R.gen (d.tile K p D)),
      (len R.G).sbDist U (i.mark D (J'.profile w)) ≤ K.d * w * exp (-r) ∧
      -R.d _ U ≤ ↑(D * w * J'.cost + c * K.d * w ^ 2 * exp s * (m + r ^ 8) : ℝ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold
