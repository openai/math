module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Palette
public import OAI.NumberTheory.RankCircuits.Window.Thin.Collapse
public import OAI.NumberTheory.RankCircuits.Window.Rail.Basic
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Twist bit at each prime. -/
abbrev Color := Nat.Primes → Bool

def clear : Color := fun _ => false

def colored (θ : Nat.Primes → ℝ) (χ : Color) (p : Nat.Primes) : ℝ :=
  if χ p then θ p + π else θ p

def hue (χ : Color) (q : PPIdx) : ℝ :=
  (if χ q.1 then (-1:ℝ) else 1) ^ ppow q

/-- Rails at primes in S. -/
structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p ∈ S, Rail (logp p) (θ p)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

open Classical in
def Tracks.strip (R : Tracks S θ) (p : Nat.Primes) (s : Set ℝ) : Measure RailPoint :=
  if h : p ∈ S then (R.rail p h).strip s else 0

def band := Set.Ioc 0 width

/-- Cell crossing interval for cells with end-grid coordinates x,y (lower ends),
translated by t. -/
def stripe (x y : ℝ) (q : PPIdx) (t : ℝ) :=
  Set.Ioc (t + max x (y-shift q)) (t + min x (y-shift q) + width)

def bank (X : ℝ) : ℝ := 10^5 * X^4
def jitter (X : ℝ) : ℝ := (2 * ⌈exp (100*X)⌉₊ : ℝ)⁻¹
def jitWeight (X : ℝ) := jitter X ^ 2 / 3

abbrev Two := Style × Style

namespace Palette

variable (P : Palette) (X : ℝ)

/-- Bank with style variation. -/
def b (a : Style) := bank X * P.z a.1

/-- Scalar profile. -/
def fb (a : Style) := P.f a.1 * P.b X a

def ff (a : Two) := P.f a.1.1 * P.f a.2.1

/-- Crossing payoff on two styles and velocities. h = mark product × hue. -/
def payoff (h : ℝ) (a : Two) (u v : ℝ) :=
  P.ff a * (P.b X a.1 * P.b X a.2 +
    h * (clip (P.C a.1) u * clip (P.C a.2) v) +
    jitWeight X * (clip (P.C a.1 / jitter X) u * clip (P.C a.2 / jitter X) v))

/-- Moment for the scalar correction. -/
def moment (a : Style) (g : ℝ → ℝ) :=
  ∫ z in band, P.fb X (P.atStyle z a) * g z

def charge (d : ℝ) (a : Two) :=
  exp (d/2) *
    (P.moment X a.1 (fun z => exp (-z/2)) * P.moment X a.2 (fun z => exp (z/2))) +
  exp (-d/2) *
    (P.moment X a.1 (fun z => exp (z/2)) * P.moment X a.2 (fun z => exp (-z/2)))

variable (R : Tracks S θ) (χ : Color)

/-- Reward at one prime-power. -/
def reward (q : PPIdx) (x y i t : ℝ) (a : Two) :=
  ∫ z, P.payoff X (i * hue χ q)
    (P.atStyle (z.1 - (t+x)) a.1, P.atStyle (z.1 + shift q - (t+y)) a.2)
    z.2.1 (rot (ppAngle θ q) z.2).1
    ∂R.strip q.1 (stripe x y q t)

/-- Cell score for x<y at translation t with mark product i. -/
def cellScore (x y i t : ℝ) (a : Two) :=
  (∑ q ∈ patch S (y-x), weight q * P.reward X R χ q x y i t a) -
    P.charge X (y-x) a

/-- Score with echoes but omitting echo-echo. -/
def echoScore (ζ g x y i t : ℝ) (a : Two) :=
  P.cellScore X R χ x y i t a + exp (-g / 2) * (
    P.cellScore X R χ (x-g) y (ζ*i) t a +
    P.cellScore X R χ (y-g) x (ζ*i) t a.swap)

def sortedScore (ζ g x y i t : ℝ) (a : Two) :=
  if x < y then P.echoScore X R χ ζ g x y i t a
  else P.echoScore X R χ ζ g y x i t a.swap

end Palette

/-- spin=false in Rank; otherwise each cell has mark ±. -/
def mark (spin a b : Bool) : ℝ :=
  if spin = true ∧ a ≠ b then -1 else 1

variable (S θ)

/-- Layout inequality for a gap. -/
def LayoutBound (χ : Color) (spin : Bool) (P : Palette) (X U D c ζ g : ℝ) : Prop :=
  ∃ R : Tracks S θ,
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
      ∀ (t : ℝ) (a : Fin n → Style),
        off s m (fun i j =>
          P.sortedScore X R χ ζ g (x i) (x j) (mark spin (σ i) (σ j)) t (a i, a j) +
          (width^2 * c - X⁻¹/4)) ≤
          D * ∑ i ∈ s, m i ^ 2

/-- Inequality for all sufficiently large and accurate echoes of sign ζ. -/
def CellBound (χ : Color) (spin : Bool) (P : Palette) (X U D c ζ : ℝ) : Prop :=
  ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - -ζ| < δ →
      LayoutBound S θ χ spin P X U D c ζ (2 * k * logp p)

/-- Two-sign tests in a short span. -/
def CellShort (χ : Color) : Prop :=
  ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∀ ζ, ζ = 1 ∨ ζ = -1 → CellBound S θ χ true P X X (X^10) 0 ζ

/-- Wide-span tests including rank debit. -/
def CellLong (χ : Color) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → (∀ a, 2*X^4 ≤ P.c a) → P.n = 1 →
      CellBound S θ χ true P X (X^(k+3)) (X^10) 0 1 ∧
      CellBound S θ χ false P X (X^(k+3)) (X^k) c' 1

structure CellTests (χ : Color) (r : ℕ) : Prop where
  raw : CellShort S θ clear
  twist : CellShort S θ χ
  long : CellLong S θ χ r

end OAI.NumberTheory.RankCircuits.Window
