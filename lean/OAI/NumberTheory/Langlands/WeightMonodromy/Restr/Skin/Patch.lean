module

public import OAI.NumberTheory.Langlands.Cluster
public import OAI.NumberTheory.Langlands.MeasureDefs
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Packet patch interface

Facts about rectangles and critical wedges ("bends") at profiles supported on
a single period with flat occupied row weights. We will patch overlap estimates
on full periods to the case of arbitrary such profiles, and then derive local
stack laws (coincidence, tilt, splitting).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real (exp)

/-- A scalar ray, rectangles at profiles up to depth, and bends at profiles with a
given price multiplier. Picture horizontal axis = profile prefix, vertical = depth;
`bend x p` takes depth `(1−t)p exp(s)` at prefix fraction `t` and slope `s`. -/
structure Skin (G X : Type*) where
  cap : ℝ → X
  rect : StepProfile G → ℝ → X
  bend : StepProfile G → ℝ → X

namespace Skin

variable {G X : Type*} [Lattice X] [Ranked X] (S : Skin G X)

def area (z : X) : ℝ := rk z - rk (S.cap 0)

/-- Laws at a single price multiplier, reading off area and lower/upper staircase
bounds for the critical bend, in windows tall enough to see it. -/
structure Fan (x : StepProfile G) (p l u : ℝ) : Prop where
  area : S.area (S.bend x p) = p * x.cost / 2
  inter {T t} : p * exp u ≤ T → t ∈ Set.Icc 0 1 →
    S.area (S.bend x p ⊓ S.rect (x.scale t) T) = (t - t^2 / 2) * (p * x.cost)
  inside {T} : p * exp u ≤ T → S.bend x p ≤ S.rect x T
  lower {t} : t ∈ Set.Icc 0 1 →
    S.rect (x.scale t) ((1-t) * (p * exp l)) ≤ S.bend x p
  upper {T t} : p * exp u ≤ T → t ∈ Set.Icc 0 1 →
    S.bend x p ≤ S.rect (x.scale t) T ⊔ S.cap ((1-t) * (p * exp u))

def meet (x y : StepProfile G) (t T : ℝ) : X :=
  S.rect (x.scale t) T ⊓ S.rect (y.scale (1-t)) T

structure Good (P : PhaseData G) (B : ℝ) : Prop where
  clip {l b x} : P.Veil l b x → b ≤ B → ∀ {T U}, 0 ≤ T → T ≤ U →
    S.rect x T = S.rect x U ⊓ S.cap T
  mono {l b b' x y} : P.Veil l b x → P.Veil l b' y → b ≤ b' → b' ≤ B →
    x ≤ y → ∀ {T}, 0 ≤ T → S.rect x T ≤ S.rect y T
  apart {l b x y} : P.Veil l b x → P.Veil l b y → P.Veil l b (x+y) → b ≤ B →
    P.Apart x y → ∀ {T}, 0 ≤ T → S.rect x T ⊓ S.rect y T ≤ S.cap 0
  fan {l b x} : P.Veil l b x → b ≤ B → ∀ {u}, l ≤ u → u ≤ l + P.L →
    x.support ≤ Band.Ico l u → ∀ {p}, 0 ≤ p → Fan S x p l u
  cluster {l j b c x y} : P.Cluster l j b c x y → b ≤ B →
    S.bend x (b*c) = S.bend y ((b*c) * exp (-(j * P.L)))
  full {l j b c x y} : P.Cluster l j b c x y → b ≤ B → P.Exact j c x y →
    P.Full b x → P.Full b y → ∀ {t T}, t ∈ Set.Icc 0 1 →
    b*c * exp (l + P.L) ≤ T →
    S.area (S.meet x y t T) ≤ t * (1-t) * (b*c * x.cost)

end Skin
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
