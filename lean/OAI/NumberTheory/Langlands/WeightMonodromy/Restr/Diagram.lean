module

public import OAI.NumberTheory.Langlands.WinDefs
public import OAI.NumberTheory.Langlands.StepProfile.FoldDefs
public import OAI.NumberTheory.Langlands.MeasureDefs

/-!
# Simultaneous restriction diagrams

Interface based on P7 r1-2, "Simultaneous Frobenius restrictions"
(diagram:main). Dual variance (jet → slab → box = dual of
section object), with horizontal position *retained*, as in P7
Jordan, not averaged; allows ramified slots on the same diagram.

* `World` specifies base parameters.
* `Diagram`: objects and arrows.
* `Diagram.Valid`: length, cutting, interpolation on sheets,
  Frobenius collisions, Chinese remaindering, translation invariance
  of joint ranks.
* `Diagram.Bounded`: joint rank estimates.

Variants or more structure (pages, wild slots) can be specified
separately.

Intervals use `Win` (persistence modules). In particular,
`X.ch a b c d` changes interval from [a,b] to [c,d], when a ≤ c
and b ≤ d. A map of windows `f` has components `f.seg a b` on
the interval [a,b].

Widths are encoded by positions x : A → ℝ; decreasing x
horizontally quotients boxes. Valid when `width x` is nonnegative.
The other variables are vertical (slabs, floors, degree).
Floors increase under quotient.

Data are total, but unconstrained outside the stated ranges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac

variable {V A G : Type}

/-- Parameters. V: places; A: horizontal addresses; G: labels.
Used with V and A fintypes, G finite nonempty, n positive. -/
structure World (V A G : Type) where
  n : V → ℝ
  addr : V → Option A
  /-- Log-prime at ordinary places. -/
  L : V → ℝ
  /-- Arithmetic Frobenius at ordinary places. -/
  frob : V → Equiv.Perm G
  ordinary : Set V
  /-- Log span allowed for masks. -/
  span : ℝ

def width [Fintype A] (x : A → ℝ) : ℝ := ∑ i, x i

/-- Mass of an order on a mask. -/
def mass (w : ℝ) (J : Band G) : ℝ := w * (J.mass / Nat.card G)

/-- Exponential moment in slope (reciprocal-radius moment). -/
def cost (w : ℝ) (J : Band G) : ℝ := w * (J.cost / Nat.card G)

namespace World

variable (W : World V A G)

def dot [Fintype V] (a : V → ℝ) : ℝ := ∑ v, W.n v * a v

def degree [Fintype V] (a : V → ℝ) : ℝ := -W.dot a

def hub (v : V) (x : A → ℝ) : ℝ :=
  (W.addr v).elim 0 x

def Short (J : Band G) : Prop := J.span ≤ W.span

/-- A sheet covers a union of phase circles exactly once.
The slope variable is s = −log(radius), so adding L uses
inverse Frobenius. -/
def Sheet (v : V) {ι : Type} [Fintype ι] (J : ι → Band G) : Prop :=
  ∃ U : G → ℝ, (∀ g, U g = 0 ∨ U g = 1) ∧
    ∀ s g, ∑ i, ((J i).profile 1).fold (W.L v) (W.frob v)⁻¹ s g = U g

/-- High mask K is a positive Frobenius iterate of low mask J. -/
def Pair (v : V) (J K : Band G) : Prop :=
  ∃ b : ℕ, 0 < b ∧ K = J.shift (-(b * W.L v)) (W.frob v ^ b)

end World

/-- Diagram data at one place. -/
structure PlaceDiagram (C : Ac) (A G : Type) where
  slab (x : A → ℝ) : Win C
  /-- Horizontal quotient (y ≤ x). -/
  shrink (x y : A → ℝ) : Mor (slab x) (slab y)
  /-- Indexed by hub, order, mask (order nonnegative, mask short). -/
  jet (r w : ℝ) (J : Band G) : Win C
  /-- s ≤ r, w ≤ u, J ≤ K. Monic at unchanged hub. -/
  send (r w : ℝ) (J : Band G) (s u : ℝ) (K : Band G) : Mor (jet r w J) (jet s u K)
  /-- From a jet to a slab (hub(x) ≤ r). -/
  emit (r w : ℝ) (J : Band G) (x : A → ℝ) : Mor (jet r w J) (slab x)

/-- Diagram data on the whole plane. -/
structure Diagram (C : Ac) (V A G : Type) where
  loc (v : V) : PlaceDiagram C A G
  box (x : A → ℝ) (a : V → ℝ) : C
  /-- Horizontal and vertical quotient (y ≤ x, a ≤ b). -/
  shrink (x : A → ℝ) (a : V → ℝ) (y : A → ℝ) (b : V → ℝ) : Mor (box x a) (box y b)
  /-- Read from a slab (l ≤ a v). -/
  read (v : V) (x : A → ℝ) (a : V → ℝ) (l t : ℝ) :
    Mor ((loc v).slab x l t) (box x a)

variable {C : Ac}

namespace PlaceDiagram

variable [Abel C] [Measured C]
variable (P : PlaceDiagram C A G) (W : World V A G) (v : V)
variable [Fintype A]

/-- Core vertical and horizontal laws with lengths scaled by n. -/
structure Basic (n : ℝ) : Prop where
  slab {x} (hx : 0 ≤ width x) : Win.Law (P.slab x) (n * width x)
  shrink_self {x} (hx : 0 ≤ width x) : P.shrink x x = aid _
  shrink_trans {x y z} (hyx : y ≤ x) (hzy : z ≤ y) (hz : 0 ≤ width z) :
    P.shrink x y ≫ₐ P.shrink y z = P.shrink x z
  shrink_epi {x y} (hyx : y ≤ x) (hy : 0 ≤ width y) (l t : ℝ) :
    ((P.shrink x y).seg l t).Epic
  /-- Binary Chinese remainder injectivity; surjectivity when
  width(y ⊓ z) = 0 follows by addition of lengths. -/
  crt {x y z} (h : y ⊔ z = x) (hw : 0 ≤ width (y ⊓ z)) (l t : ℝ) :
    ((P.shrink x y).seg l t).ker ⊓ ((P.shrink x z).seg l t).ker = ⊥
  jet (r : ℝ) {w J} (hw : 0 ≤ w) (hJ : W.Short J) :
    Win.Law (P.jet r w J) (n * mass w J)
  send_self (r : ℝ) {w J} (hw : 0 ≤ w) (hJ : W.Short J) :
    P.send r w J r w J = aid _
  send_trans {r r' r'' w w' w'' J J' J''}
      (hrr' : r' ≤ r) (hr'r'' : r'' ≤ r')
      (hw : 0 ≤ w) (hww' : w ≤ w') (hw'w'' : w' ≤ w'')
      (hJJ' : J ≤ J') (hJ'J'' : J' ≤ J'') (hJ'' : W.Short J'') :
    P.send r w J r' w' J' ≫ₐ P.send r' w' J' r'' w'' J'' = P.send r w J r'' w'' J''
  send_mono (r : ℝ) {w w' J J'} (hw : 0 ≤ w) (hww' : w ≤ w')
      (hJJ' : J ≤ J') (hJ' : W.Short J') (l t : ℝ) :
    ((P.send r w J r w' J').seg l t).Monic
  send_emit {x r r' w w' J J'} (hx : 0 ≤ width x)
      (hrr' : r' ≤ r) (hr' : W.hub v x ≤ r')
      (hw : 0 ≤ w) (hww' : w ≤ w') (hJJ' : J ≤ J') (hJ' : W.Short J') :
    P.send r w J r' w' J' ≫ₐ P.emit r' w' J' x = P.emit r w J x
  emit_shrink {x y r w J} (hyx : y ≤ x) (hy : 0 ≤ width y)
      (hr : W.hub v x ≤ r) (hw : 0 ≤ w) (hJ : W.Short J) :
    P.emit r w J x ≫ₐ P.shrink x y = P.emit r w J y

/-- Ordinary laws. -/
structure Ordinary (n : ℝ) : Prop where
  /-- Radial subdivision generates (independence follows by lengths). -/
  cover {ι : Type} [Fintype ι] (r : ℝ) {w J} (hw : 0 ≤ w) (hJ : W.Short J)
      (K : ι → Band G) (h : Finset.univ.sup K = J) (l t : ℝ) :
    (Finset.univ.sup fun i => ((P.send r w (K i) r w J).seg l t).range) = ⊤
  sheet {ι : Type} [Fintype ι] {x} (hx : 0 ≤ width x) {r} (hr : r = W.hub v x)
      {w} (hw : 0 ≤ w) (J : ι → Band G) (hJ : ∀ i, W.Short (J i)) (hs : W.Sheet v J)
      {l t} (hlt : l ≤ t) :
    (len C).sb (Finset.univ.sup fun i => ((P.emit r w (J i) x).seg l t).range) =
      n * (t - l) * min (width x) (∑ i, mass w (J i))
  /-- Collision, forward. -/
  forward (r : ℝ) {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u)
      (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K) {l t}
      (hlt : t - l ≤ (u - w) * (Real.exp K.left * W.L v)) :
    ∃ f : Mor (P.jet r w J l t) (P.jet r u K l t), f.Monic ∧
      ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
        f ≫ₐ (P.emit r u K x).seg l t = (P.emit r w J x).seg l t
  /-- Collision, reverse (one order step). -/
  reverse {x} (hx : 0 ≤ width x) {r} (hr : W.hub v x ≤ r)
      {w u u' J K} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
      (hJ : W.Short J) (hK : W.Short K) (hp : W.Pair v J K)
      {l s t} (hst : s ≤ t)
      (hls : s - l ≤ (w - (u - u')) * (Real.exp K.left * W.L v))
      (hlt : (w + u') * (Real.exp K.right * W.L v) ≤ t - l) :
    ((P.emit r u K x).seg l s ≫ₐ (P.slab x).ch l s l t).range ≤
      ((P.emit r w J x).seg l t).range ⊔ ((P.emit r u' K x).seg l t).range

end PlaceDiagram

namespace Diagram

variable (D : Diagram C V A G) (W : World V A G)

/-- Test on one jet. -/
def test (v : V) (x : A → ℝ) (a : V → ℝ) (r w : ℝ) (J : Band G) (l t : ℝ) :
    Mor ((D.loc v).jet r w J l t) (D.box x a) :=
  ((D.loc v).emit r w J x).seg l t ≫ₐ D.read v x a l t

variable [Abel C] [Measured C]

/-- Rank for a list of tests, with relative depths from the floor. -/
def rank (x : A → ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (r w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ) : ℝ :=
  (len C).sb (Finset.univ.sup fun i =>
    (D.test (v i) x a (r i) (w i) (J i) (a (v i)) (a (v i) + t i)).range)

variable [Fintype V] [Fintype A]

/-- Algebraic laws of the diagram. -/
structure Valid : Prop where
  basic (v : V) : (D.loc v).Basic W v (W.n v)
  ordinary {v : V} (hv : v ∈ W.ordinary) : (D.loc v).Ordinary W v (W.n v)
  len_box {x} (hx : 0 ≤ width x) (a) :
    len C (D.box x a) = width x * max (W.degree a) 0
  shrink_self {x} (hx : 0 ≤ width x) (a) :
    D.shrink x a x a = aid _
  shrink_trans {x y z a b c} (hyx : y ≤ x) (hzy : z ≤ y) (hz : 0 ≤ width z)
      (hab : a ≤ b) (hbc : b ≤ c) :
    D.shrink x a y b ≫ₐ D.shrink y b z c = D.shrink x a z c
  shrink_epi {x y a b} (hyx : y ≤ x) (hy : 0 ≤ width y) (hab : a ≤ b) :
    (D.shrink x a y b).Epic
  crt {x y z} (h : y ⊔ z = x) (hw : 0 ≤ width (y ⊓ z)) (a) :
    (D.shrink x a y a).ker ⊓ (D.shrink x a z a).ker = ⊥
  ch_read (v : V) {x} (hx : 0 ≤ width x) {a l t l' t'} (hl : l ≤ l') (ht : t ≤ t')
      (hla : l' ≤ a v) :
    ((D.loc v).slab x).ch l t l' t' ≫ₐ D.read v x a l' t' = D.read v x a l t
  read_shrink (v : V) {x y a b l} (hyx : y ≤ x) (hy : 0 ≤ width y)
      (hab : a ≤ b) (hla : l ≤ a v) (t : ℝ) :
    D.read v x a l t ≫ₐ D.shrink x a y b =
      ((D.loc v).shrink x y).seg l t ≫ₐ D.read v y b l t
  floor_kernel {x} (hx : 0 ≤ width x) {a b} (hab : a ≤ b) :
    (D.shrink x a x b).ker =
      Finset.univ.sup fun v => (D.read v x a (a v) (b v)).range
  translate {x} (hx : 0 ≤ width x) {a b} (hab : W.degree a = W.degree b)
      {ι : Type} [Fintype ι] (v : ι → V) (r w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ)
      (hr : ∀ i, W.hub (v i) x ≤ r i) (hw : 0 ≤ w) (hJ : ∀ i, W.Short (J i)) :
    D.rank x a v r w J t = D.rank x b v r w J t

end Diagram

/-- A budget predicate `B H d T w J e` on width, degree, total depth,
order, mask, error. When true, we require the joint rank bound with
that additive error. -/
abbrev Budget (G : Type) := ℝ → ℝ → ℝ → ℝ → Band G → ℝ → Prop

namespace Diagram

variable [Abel C] [Measured C] [Fintype V] [Fintype A]
variable (D : Diagram C V A G) (W : World V A G)

/-- Joint rank bounds ("RR"), one mask tested at all places (t_v can be zero).
Submasks and order prefixes through lesser depths are then also controlled.
-/
def Bounded (B : Budget G) : Prop :=
  ∀ ⦃x⦄, 0 ≤ width x → ∀ ⦃a⦄, 0 ≤ W.degree a → ∀ ⦃t⦄, 0 ≤ t →
    ∀ ⦃w⦄, 0 < w → ∀ ⦃J⦄, W.Short J →
    ∀ ⦃e⦄, B (width x) (W.degree a) (W.dot t) w J e →
    D.rank x a id (fun v => W.hub v x) (fun _ => w) (fun _ => J) t ≤
      width x * cost w J + W.degree a * mass w J + e

end Diagram

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
