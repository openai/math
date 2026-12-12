module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface

/-!
# *p-adic Schanuel* buffer and pool estimate statements

Explicit estimates in the base-five appendix (also valid in other bases
in our conventions, including the binary case treated in *Arithmetic estimates*).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open Arena

/-!
## UniformPointComparison (L11172–11181)
-/

namespace DigitRing

variable [Digit]

/-- Borrow out of a digit window. -/
def borrows {n : ℕ} (x y : DigitRing n) : Prop :=
  ZMod.val x < ZMod.val y

/-- A block edge neighborhood (blocks of height k digits,
neighborhood of r units). -/
def nearEdge {n : ℕ} (k r : ℕ) (x : DigitRing n) : Prop :=
  let q := Digit.val ^ k
  let l := ZMod.val x % q
  l < r ∨ q ≤ l + r

structure BufferResults : Prop where
  borrow_identity {n : ℕ} (x y : DigitRing n) :
    (borrows x y ∧ ZMod.val (x-y) + ZMod.val y = ZMod.val x + Digit.val ^ n) ∨
    (¬ borrows x y ∧ ZMod.val (x-y) + ZMod.val y = ZMod.val x)
  predict {n h : ℕ} (hh : h ≤ n) (x y : DigitRing n) :
    let top := fun z : DigitRing n => DigitRing.cut (n-h) h z
    top x ≠ top y → (borrows x y ↔ borrows (top x) (top y))
  top_collision {n h : ℕ} (hh : h ≤ n) (y : DigitRing n) :
    (unif (DigitRing n)).prob (fun x => DigitRing.cut (n-h) h x = DigitRing.cut (n-h) h y)
      = ((Digit.val : ℝ)^h)⁻¹
  increment_cases {h : ℕ} (x : DigitRing h) :
    ZMod.val (x+1) = ZMod.val x + 1 ∨
    ZMod.val (x+1) + Digit.val ^ h = ZMod.val x + 1
  increment (h : ℕ) :
    (unif (DigitRing h)).prob
      (fun x => ZMod.val (x+1) + Digit.val ^ h = ZMod.val x + 1)
      = ((Digit.val : ℝ)^h)⁻¹
  crossing {n k : ℕ} (hk : k ≤ n) (r : ℕ) (z : ℤ) (hz : |z| ≤ r) (x : DigitRing n)
      (h : ZMod.val x / Digit.val ^ k ≠ ZMod.val (x + (z : DigitRing n)) / Digit.val ^ k) :
    nearEdge k r x
  edge_prob {n k : ℕ} (hk : k ≤ n) (r : ℕ) :
    (unif (DigitRing n)).prob (nearEdge k r) ≤ 2 * r / (Digit.val : ℝ)^k

end DigitRing

/-- Explicit geometric assertions of *p-adic Schanuel* L11172ff. -/
def BufferClaim : Prop := ∀ [Digit], DigitRing.BufferResults

/-- A uniform low-tail test estimate, to be used with the comparator
estimates: whenever the low digits split off cold as there, we can act
arbitrarily on them and on a fresh cold register (including controlled
changes of single digits). -/
def LowTestClaim : Prop :=
  ∀ [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm)
    (ι : Type) [Finite ι] (B : DigitBand ι) (v : A (Labels B)),
    Lower t.l v →
    ∀ (j : ℤ) (δ : ℝ), B.Split t .low j v δ →
    ∀ (Y : Type) [Alphabet Y] (p : Equiv.Perm (Labels B × Y)),
      let upper := fun a => ((B.cut (fun _ => j)).split a).2
      let w := v ⊠ A.anchor Y t.l
      (∀ a, upper (p a).1 = upper a.1) →
        dist (run p w) w ≤ 4 * δ

/-!
## Geometry and entropy estimates for rotations (*p-adic Schanuel* L11198–11207)
-/

namespace Pool

open Cube OAI.NumberTheory.Transcendence.MixedTate.Interpolation

/- Use `Law.H` on finite random variables (laws have finite support).
Estimates here are **uniformly for each pool value**, exactly the
conditioning convention in L11204. So in these statements the pool
itself isn't even required to have a law; the common law is the uniform
law on labels.

At each sufficiently large fixed radius, the estimates apply to *any* implementation of
an orthogonal matrix (with a common budget). Thus in particular to the
implementation given by rotation after any fixed translation, as in the
pool estimates.

We use actual coordinate-wise crossing counts (then average over
uniform labels), not a sampled coordinate. Bounds given on the *sums*
over wires or over copies, not normalized.
-/

variable [Digit]
variable {I : Type} {n : ℕ}

/-- Indices of blocks at scale k (side the value of digit k). -/
def blocks (k : ℤ) (x : I → ℝ) : I → ℤ :=
  fun j => ⌊x j / tick k⌋

/-- Digits from position k up. -/
def through (k : ℤ) (x : box I n) :=
  (((radial n).cut (fun _ => k)).split x).2

/-- Conditioned-on-pool coarse prediction in physical coordinates.
f is the cube model. Evaluate (even if on wall) at lower corner,
rescaling from label positions by a full radius. -/
def coarsePrediction (f : (I → ℝ) → I → ℝ) (x : box I n) : I → ℝ :=
  let scale := tick (n:ℤ)
  let y := f (fun j => (⌊x.xy j⌋ : ℤ) / scale)
  fun j => scale * y j

def rss {I : Type} [Fintype I] (x y : I → ℝ) : ℝ :=
  Real.sqrt (∑ j, (x j - y j) ^ 2)

variable [Fintype I]

structure CoarseTest
    (a : Bond) (C ε K exc : ℝ) (i : ℕ)
    (f : (I → ℝ) → I → ℝ) (p : Equiv.Perm (box I n)) :
    Prop where
  prediction :
    (unif _).prob (fun x =>
      √(Nat.card I) * (1 + K * tick (-(n:ℤ))) <
        rss (coarsePrediction f x) (p x).xy) ≤ exc
  crossing :
    ∑ j, (unif _).prob (fun x =>
      blocks i (coarsePrediction f x) j ≠ blocks i (p x).xy j)
      ≤ C * Nat.card I * √(tick (-(i:ℤ))) + ε
  correction_entropy :
    shannon (fun x => blocks i (p x).xy - blocks i (coarsePrediction f x)) ≤
      Nat.card I * a.fee i + ε
  conditional :
    shannon (fun x => (through 0 x, through i (p x))) - shannon (through (I:=I) (n:=n) 0)
      ≤ Nat.card I * a.fee i + ε

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Was copy j affected above the depth? -/
def affected (R : ℕ) (x x' : box (κ × ι) n) (j : κ) : Prop :=
  ∃ k, through (-(R:ℤ)) x (j,k) ≠ through (-(R:ℤ)) x' (j,k)

/-- Positions below the fine cut are fair game; no independence needed. -/
def cutoff (R i : ℕ) : ℤ := -2 * (R:ℤ) - i

open scoped Classical in
def resend {Y : Type} (R : ℕ) (x x' : box (κ × ι) n) (msg : κ → Y) :
    κ → Option Y :=
  fun j => if affected R x x' j then some (msg j) else none

/-- Reading all coarse digits and also the statistic of the R digits
below the radix point, in each copy. -/
def readings {R : ℕ} {Y : κ → Type} (h : (Region.dark R).all ι ≤ radial n)
    (F : (j : κ) → innerLabels ι R → Y j) (x : box (κ × ι) n) :=
  fun j => DigitBand.focusHead h (F j) ((radial n).rows x j)

/-- Estimates for one coupling of uniform (conditional on pool) inputs.
Require their outputs to agree above the cutoff, i.e., changes only in
positions below that cut.

The `correction` field estimates the entropy cost of sending integer-part
corrections plus a linear-in-R payload per affected copy; the `conditional`
field gives the resulting estimate for the reading statistics themselves.
-/
structure FineTest
    (a : Bond) (C ε L exc : ℝ) (R i : ℕ)
    {Ω : Type} (μ : Law Ω)
    (x x' : Ω → box (κ × ι) n) : Prop where
  change :
    μ.prob (fun ω =>
      √(Nat.card (κ × ι)) * 2 * tick (cutoff R i) < rss (x ω).xy (x' ω).xy) ≤ exc
  crossing :
    ∑ j : κ × ι, μ.prob (fun ω =>
      through (-(R:ℤ)) (x ω) j ≠ through (-(R:ℤ)) (x' ω) j)
      ≤ C * Nat.card (κ × ι) * √(tick (-(R:ℤ) - i)) + ε
  affected_copies :
    ∑ j, μ.prob (fun ω => affected R (x ω) (x' ω) j)
      ≤ C * Nat.card (κ × ι) * √(tick (-(R:ℤ) - i)) + ε
  correction (Y : Type) [Finite Y] (size : Real.log (Nat.card Y) ≤ L * (R + 1))
      (msg : Ω → κ → Y) :
    μ.H (fun ω =>
      (blocks 0 (x' ω).xy - blocks 0 (x ω).xy, resend R (x ω) (x' ω) (msg ω))) ≤
      Nat.card κ * a.fee i + ε
  conditional (Y : κ → Type) (h : (Region.dark R).all ι ≤ radial n)
      (F : (j : κ) → innerLabels ι R → Y j) :
    μ.H (fun ω => (readings h F (x ω), readings h F (x' ω))) -
      μ.H (fun ω => readings h F (x ω)) ≤ Nat.card κ * a.fee i + ε

/-- Hypothesis for fine estimates: two inputs uniform, outputs agree
through the cutoff. -/
structure Paired {Ω : Type} (p : Equiv.Perm (box I n)) (k : ℤ) (μ : Law Ω)
    (x x' : Ω → box I n) : Prop where
  uniform : μ.map x = unif _
  uniform' : μ.map x' = unif _
  same (ω : Ω) : through k (p (x ω)) = through k (p (x' ω))

/-- Coarse part: eventual in radius n (uniform over implementations).
Main errors have an exponential bound, entropy bounds too (in i);
crossing exponent 1/2 as in *p-adic Schanuel*. No dependence of the final
bounds in i (after normalizing by total wire count) on dimension.

Fine part: here ι counts real wires per copy (constants may depend on this),
κ copies. Fixed L (allowed resend rate per affected copy). -/
structure Estimates : Prop where
  coarse :
    ∃ (a : Bond) (C : ℝ), 0 < C ∧
     ∀ (I : Type) [Fintype I] [DecidableEq I] (K : ℝ),
      ∃ b : Bond, ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
       ∀ {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        CoarseTest a C ε K (b.fee n) i f p

  fine (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :
    ∃ (a : Bond) (C : ℝ), 0 < C ∧
     ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K : ℝ),
      ∃ b : Bond, ∀ (R i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
       (Region.dark R).all ι ≤ radial n ∧
       ∀ {g : Matrix (κ × ι) (κ × ι) ℝ} {p : Equiv.Perm (box (κ × ι) n)} {s f},
        star g * g = 1 → Tracks K s g f p →
        ∀ {Ω : Type} {μ : Law Ω} {x x'}, Paired p (cutoff R i) μ x x' →
          FineTest a C ε L (b.fee n) R i μ x x'

  /-- The fresh swap experiment: on a uniform pair (input, fresh low digits),
  replace the low digits of the output by the fresh ones. This is one of
  the allowed couplings. -/
  swap {I : Type} [Fintype I] {n : ℕ} (p : Equiv.Perm (box I n)) (k : ℤ) :
    let r := ((radial (ι := I) n).cut (fun _ => k)).split
    Paired p k (unif _) Prod.fst
      (fun (x,y) => p.symm (r.symm (y, through k (p x))))

  through_blocks {I : Type} [Fintype I] {n : ℕ} (k : ℤ)
      (lo : -(n:ℤ) ≤ k) (hi : k ≤ n) (x : box I n) (j : I) :
    blocks k x.xy j = (ZMod.val (through k x j) : ℤ)

  /-- Translation (possibly specified by a pool value), then rotation. -/
  pool (I : Type) [Fintype I] [DecidableEq I] (K : ℝ) :
    ∃ J, ∀ {n} {g : Matrix I I ℝ} {p : Equiv.Perm (box I n)},
      star g * g = 1 → Implements K g p →
      ∀ v, Implements J g ((Equiv.addRight v).trans p)
  /-- In particular the entropy-rate envelope is summable. -/
  summable (a : Bond) : Summable a.fee
end Pool

/-- The pool estimates of *p-adic Schanuel* L11198–11207. -/
def PoolClaim : Prop := ∀ [Digit], Pool.Estimates

end OAI.NumberTheory.Transcendence.PeriodBounds
