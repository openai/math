module

public import OAI.NumberTheory.RankCircuits.Assembly.Recipe
public import OAI.NumberTheory.RankCircuits.Assembly.Gain
public import OAI.NumberTheory.RankCircuits.Window.Cell.Tests

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

open Window MeasureTheory

namespace Strip

variable (q : Strip)

/-- Profiles on log-frequency. -/
def f (x : ℝ) := q.m * exp (q.x-x)
def clipAt (x : ℝ) := q.C * exp ((x-q.x)/2)
def bankAt (x : ℝ) := q.b * exp ((x-q.x)/2)

def mass := ∫ x in q.band, q.f x

/-- Vertical and horizontal totals encoded by the two signs. -/
def moment (a : ℝ) := ∫ x in q.band, q.f x * q.bankAt x * exp (a*x)

def meet (q' : Strip) (p : PPIdx) : Set ℝ :=
  {x | x ∈ q.band ∧ x + shift p ∈ q'.band}

def pay (q' : Strip) (d : Recipe) (h x y u v : ℝ) :=
  q.f x * q'.f y *
    (q.bankAt x * q'.bankAt y +
      h * (Window.clip (q.clipAt x) u * Window.clip (q'.clipAt y) v) +
      d.η^2/3 * (Window.clip (q.clipAt x/d.η) u * Window.clip (q'.clipAt y/d.η) v))

/-- Arc collision reward function, integrated against rail. -/
def reward (q' : Strip) (d : Recipe) {S θ} (R : Tracks S θ) (χ : Color) (p : PPIdx) :=
  Window.weight p * ∫ z, q.pay q' d (q.σ * q'.σ * hue χ p)
    z.1 (z.1 + shift p) z.2.1 (rot (ppAngle θ p) z.2).1
    ∂R.strip p.1 (q.meet q' p)

end Strip

structure Return where
  p : Nat.Primes
  k : ℕ
  ζ : ℝ
  hk : 0 < k
  sign : ζ = 1 ∨ ζ = -1

namespace Return

variable (e : Return)

def gap := 2 * e.k * logp e.p

def error (d : Recipe) (θ : Nat.Primes → ℝ) :=
  √(1 + e.ζ * cos (2 * e.k * θ e.p)) + (1-e.ζ)/2 * d.η

structure Pair (q q' : Strip) : Prop where
  x : q'.x = q.x - e.gap
  ℓ : q'.ℓ = q.ℓ
  m : q'.m = q.m * exp (-e.gap/2)
  C : q'.C = q.C
  b : q'.b = q.b
  σ : q'.σ = e.ζ * q.σ

end Return

/-- Edges labeled by a prime and one of the two crossing multiplicities.
-/
structure Step (I : Type) where
  q : PPIdx
  low : I
  high : I

/-- Data for layout budget. `(i,false)` is the main strip,
`(i,true)` its echo strip shifted left. -/
structure Layout (I E : Type) where
  d : Recipe
  ret : Return
  slot : I × Bool → Strip
  step : E → Step (I × Bool)

namespace Layout

variable {I E : Type} (L : Layout I E)

structure Legal (S : Set Nat.Primes) : Prop where
  prime : L.ret.p ∈ S
  pairs : ∀ i, L.ret.Pair (L.slot (i,false)) (L.slot (i,true))
  rank : L.d.rank = true → L.ret.ζ = 1 ∧ ∀ j, (L.slot j).σ = 1
  separate : ∀ j j' x, x ∈ (L.slot j).band → x ∈ (L.slot j').band → j = j'
  span : ∀ i j, (L.slot (i,false)).x + (L.slot (i,false)).ℓ <
    (L.slot (j,false)).x + logp L.ret.p
  edges : ∀ a, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p
  injective : Function.Injective L.step
  route : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
    (L.step a).low ≠ (L.step b).high ∧
    ((L.step a).low = (L.step b).low ∨ (L.step a).high = (L.step b).high →
      (L.step a).q = (L.step b).q)

variable [Fintype I] [Fintype E]

def reward {S θ} (R : Tracks S θ) (χ : Color) :=
  ∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q

def moment (a) := ∑ j, (L.slot j).moment a

def cover := L.moment (-1/2) * L.moment (1/2)

def mass := ∑ j, (L.slot j).mass

def cost := ∑ j, (L.slot j).cost L.d

def debit {r} (G : Gear r) :=
  if L.d.rank then (2 - 2/L.d.N) * G.g * L.mass else 0

def Bound {r S θ} (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) : Prop :=
  L.reward R χ - L.cover ≤
    G.charge * (1 + 30/L.d.N) - L.debit G +
    K * (L.cost + L.ret.error L.d θ * L.cover)

end Layout

def Budget {r S θ} (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
    L.Legal S → (L.d.rank = true → χ = clear) → L.Bound G R χ K

/-- Game budget hypothesis. -/
def Budgets (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℝ) : Prop :=
  ∀ G : Gear r, ∃ (R : Tracks S θ) (K : ℝ),
    1 ≤ K ∧ Budget G R clear K ∧ Budget G R χ K
