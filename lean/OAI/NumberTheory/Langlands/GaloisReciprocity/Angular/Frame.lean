module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMPoint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare
public import OAI.NumberTheory.Langlands.ScoreClip

/-!
# Frame: geometric input to angular synthesis

Parameters deliberately loose.

* `m` absorbs background constants of all types. The temperature
  `1 / √(J log N)` uses `Stage.DeepRange` radices.
* `T` arbitrarily large; choose surface stage with resolution `exp(3*T)`.
* Work on one `Ribbon`, among locations in the same district coset.
* Purpose: synthesize markers for real vector probes, aimed at
  directions `v` on pixels of slots (time bands).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Tiles Tiles.Stage Real

/-- Number of CM weights, real dimension, working bound, horizon. -/
structure Tempo where
  d : ℕ
  r : ℕ
  m : ℕ
  T : ℝ

namespace Tempo
variable (c : Tempo)

/-- Precision parameter for the fine mesh. -/
def P : ℝ := exp (3*c.T)

/-- Fast budget base. -/
def q : ℝ := exp (c.m^10*c.T)

/-- CM length. -/
def L : ℝ := c.m^30*c.T

/-- Distance for the auxiliary time bands in activation comparisons. -/
def horizon : ℝ := 10^9 * (c.m^10*c.T)

/-- Parameters for a CM construction. -/
structure Plan where
  n : ℕ
  N : ℕ
  J : ℕ
  [grid : NeZero n]
  [radix : NeZero N]
  ok : DeepRange 1 c.T n N J

namespace Plan

attribute [instance] grid radix

def u {c : Tempo} (p : c.Plan) : ℝ := 1 / √(p.J * log p.N)

end Plan
end Tempo

variable {c : Tempo}
variable {K : Sky} {S : Static}

/-- A signed upper bound on fees of all symmetric clips. -/
def Clipped {X : Screen S} (f : Fee X) {A : Alphabet} (x : X.Flag A) (cost : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → f.pay (x.clip (-R) R) ≤ ↑cost

/-- Pricing of a flag for each radius parameter, after adding some
small coupon in the trivial register (think: winding by depth). -/
def Windable {X : Screen S} (f : Fee X) {A : Alphabet} (x : X.Flag A)
    (cost : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ u : X.Flag finiteKit.unit, u.InRange (-r⁻¹) (r⁻¹) ∧
    Clipped f (x + X.run (.bare A) u) (cost r)

/-- Alphabet of modular masks. -/
abbrev MaskTape (N d J : ℕ) [NeZero N] : Alphabet := .ofFinite (W N d J)

/-- Graph reading, w apparent only through its paint₍p₎. -/
def Packet.graph {N d J : ℕ} [NeZero N] (p : Packet N d) :
    Port (MaskTape N d J) ((MaskTape N d J).prod (MaskTape N d J)) where
  get x := (x.1 : W N d J) - p.paint x.2
  put x z := ((z : W N d J) + p.paint x.2, x.2)
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

/-- Pixels and directions on a fixed ribbon, choosing a side for positive probes. -/
structure Frame (c : Tempo) (K : Sky) where
  ribbon : Ribbon K
  /-- The side for positive probes. -/
  positive : Side
  pix (s : Side) (b : Band) : Pixel (ribbon.slot s b)
  v (s : Side) (b : Band) : (pix s b).pane → Vec c.r

namespace Frame

variable (f : Frame c K)

abbrev X (s : Side) (b : Band) := f.ribbon.slot s b
abbrev Pane (s : Side) (b : Band) := (f.pix s b).pane

/-- Packet coordinates matching along shots in the chosen orientation. -/
structure Paint (p : c.Plan) where
  ω : Tone c.d c.r
  packet (s : Side) (b : Band) : f.Pane s b → Packet p.N c.d

namespace Paint

variable {f} {p : c.Plan} (w : f.Paint p)

def model (s : Side) (b : Band) (i : f.Pane s b) : Vec c.r :=
  if s = f.positive then (w.packet s b i).A w.ω else (w.packet s b i).B w.ω

/-- Match for every shot pane pair from the negative to positive side.
For a given prime only two possible tuples of Gaussian multipliers.
Require bounded even on inactive choices; then choose ones. -/
def Matches : Prop :=
  ∀ (q : Nat.Primes), K.good q →
  ∃ t : Bool → Fin c.d → GaussianInt,
    (∀ e i, ‖(t e i : ℂ)‖ ≤ exp c.L ∧ IsUnit (reduceTint p.N (t e i))) ∧
    ∀ (b b' : Band), FitsBand c.horizon b → FitsBand c.horizon b' →
    ∀ (i : f.Pane f.positive.flip b) (j : f.Pane f.positive b'),
    ∀ x y,
      ((f.pix _ _).shape i).thick x ≠ 0 →
      ((f.pix _ _).shape j).thick y ≠ 0 →
      Joins K (shot f.positive.flip q) x y →
      let u := w.packet _ _ i
      let v := w.packet _ _ j
      u.Match v c.L p.n ∧ ∃ e, ∀ l, (v.β l : Tint p.N) = reduceTint p.N (t e l) * (u.β l : Tint p.N)

/-- Leaf criterion. Suppose a permutation recipe does the job for
compatible rotations locally. Then going from source to (almost)
target costs little. More precisely:
* x is the cheap source, x₀ a nearby reference, y the desired target;
  all bounded flags.
* Hypothesis: in each pane, the packet probe vector is
  `w.model` and the actual direction vector is `f.v`. Whenever U
  approximately rotates one to the other there, the associated
  permutation takes x₀ to y (approximately) on that pane, even
  after restricting to any location mask within it.
* Conclusion: y is close to a version y' with little fee increase
  over x.
-/
def Leaf (F : Surface K S) (s : Side) (b : Band) : Prop :=
  ∀ (R η : ℝ), 0 ≤ R → 0 ≤ η →
    ∀ (A : Alphabet) (g : (Vec c.r → Vec c.r) → Equiv.Perm A),
    ∀ x x₀ y : (F.slot (f.X s b)).Flag A,
    x.InRange (-R) R → x₀.InRange (-R) R → y.InRange (-R) R → x.d1 x₀ ≤ η →
    (∀ (i : f.Pane s b) (U : Vec c.r → Vec c.r),
      Rotates p.n U (w.model s b i) (f.v s b i) →
      ∀ (z : Shape K) (h : z.Mask ((f.pix s b).shape i)), z.side = s →
      let B := F.res (h.trans ((f.pix s b).partition.mask i))
      (B.flag (rename (g U) x₀)).d1 (B.flag y) ≤ η) →
    ∃ y' : (F.slot (f.X s b)).Flag A, y'.InRange (-R) R ∧
      y.d1 y' ≤ c.m * η + R * exp (-c.P) ∧
      (F.fee _).toll R y' ≤ (F.fee _).toll R x +
        ↑(b.cost s c.m * (R + c.P ^ c.m * η))

/-- Wound heat tag on the graph over the slot. -/
def Wind (F : Surface K S) (C : Climate S) (s : Side) (b : Band) : Prop :=
  Windable (F.fee _)
    ((f.pix s b).paint F fun i =>
      C.tag ((w.packet s b i).graph (J := p.J)) p.u)
    (fun r => b.cost s c.m r)

/-- CM paint properties. -/
structure Good (F : Surface K S) (C : Climate S) : Prop where
  tone : w.ω.Bounded c.L
  bounded (s : Side) (b : Band) (hb : FitsBand c.horizon b) (i : f.Pane s b) :
    (w.packet s b i).Bounded c.L
  matches' : w.Matches
  leaf (s : Side) (b : Band) (hb : FitsBand c.T b) : w.Leaf F s b
  wind (s : Side) (b : Band) (hb : FitsBand c.T b) : w.Wind F C s b

end Paint

/-- Frame properties. -/
structure Good (F : Surface K S) (C : Climate S) : Prop where
  pooled : Ribbon.Law c.m F f.ribbon
  /-- Large primes good. -/
  primes (q : Nat.Primes) : c.m ≤ log q.val → K.good q
  energy (s : Side) (b : Band) (hb : b.Good) :
    (f.X s b).Regular ∧ (f.X s b).energy ≤ b.cost s c.m
  budget (s : Side) (b : Band) (hb : b.Good) :
    (∀ i, ((f.pix s b).shape i).Regular) ∧
    ∑ i, ((f.pix s b).shape i).energy ≤ b.cost s c.m c.P
  paint (p : c.Plan) : ∃ w : f.Paint p, w.Good F C
  slope (s : Side) (b : Band) (hb : b.Good) {A} (x : (F.slot (f.X s b)).Cut A) :
    (↑((f.X s b).energy - b.cost s c.m * (1-rk x) ^ ((3:ℝ)/4)) : EReal)
      ≤ (F.fee _).bill x

/-- Chamber: direction criterion on one ribbon.
Used with two complementary ribbons. -/
structure Aims (α β : K.Z → Fin c.r → ℝ) : Prop where
  low : f.positive = .low
  close (s : Side) (b : Band) (hb : FitsBand c.T b)
    (i : f.Pane s b) (z : K.Z) (hz : ((f.pix s b).shape i).thick z ≠ 0)
    (j : Fin c.r) :
    |f.v s b i j - (if s = .low then α else β) z j| ≤ exp (-c.P)

/-- Tiles: the frame associated to a stage. -/
def tiles {M : Mission} (L : Stage M) (d m : ℕ) (T : ℝ) : Frame ⟨d, M.r, m, T⟩ L.K where
  ribbon := .home L.D
  positive := .high
  pix := L.pix
  v s b := L.dir s b M.d

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
