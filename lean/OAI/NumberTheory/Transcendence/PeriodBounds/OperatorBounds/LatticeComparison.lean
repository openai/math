module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations

/-!
# Presentation calculus: the lattice and comparisons

*Arithmetic estimates*, including B.4 (in conjunction with the raw PP results).
Both places as in *p-adic Schanuel*. For every PriceSystem, variable frame and dimension
scale, on valid elements of the ambient lattice. Many rules even on all
ambient elements (and then for matrices over whole field), convenient for
completions.

Structure of statements adapted from Ambient (based on `Schanuel.Presentation` and
`PadicSchanuel.Lattices`), Valid; see also Call Basic and ShearRoutes. See
sources for further credits.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter

namespace LedgerShop

variable {ι : Type} [Hot] (C : PriceSystem ι) (d : Bulk ι)

/-- A lattice with strictly increasing valuation, shifts and calls.
This also makes the valid locus such a lattice (see closure below). -/
structure LatticeRules (X : Frame ι) : Prop where
  modular (x y z : AmbientLattice C d X) (h : x ≤ z) : (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z)
  strict : StrictMono (vol : AmbientLattice C d X → _)
  valuation (x y : AmbientLattice C d X) :
    vol (x ⊔ y) + vol (x ⊓ y) = vol x + vol y
  legal (x : AmbientLattice C d X) : vol x ∈ HeightGroup.legal
  order (x y : AmbientLattice C d X) : gap x y = 0 ↔ x ≤ y
  nonneg (x y : AmbientLattice C d X) : 0 ≤ gap x y
  triangle (x y z : AmbientLattice C d X) : gap x z ≤ gap x y + gap y z
  join (x y z : AmbientLattice C d X) : gap (x ⊔ z) (y ⊔ z) ≤ gap x y
  meet (x y z : AmbientLattice C d X) : gap (x ⊓ z) (y ⊓ z) ≤ gap x y
  via_merge (x y : AmbientLattice C d X) : x.merge y 1 = x ⊔ y
  via_graph (x y : AmbientLattice C d X) : x.guardAlong y 1 = x ⊓ y
  /-- Order isomorphism, i.e. lattice automorphism. -/
  shift_iso (s : ℝ) : ∃ e : AmbientLattice C d X ≃o AmbientLattice C d X,
    (∀ x, e x = shift x s) ∧ (∀ x, e.symm x = shift x (-s))
  increasing (x : AmbientLattice C d X) : Monotone (shift x)
  weight (x : AmbientLattice C d X) (s : ℝ) :
    vol (shift x s) = vol x + trim C.ultra (fun i => (s * X.dim i) / d i)
  price (x y : AmbientLattice C d X) (s : ℝ) :
    call x y s = vol (x ⊔ shift y (-s)) - vol x

structure ClosureRules (σ : Kind) (X Y : Frame ι) : Prop where
  join (x y : AmbientLattice C d X) : x.Valid σ → y.Valid σ → (x ⊔ y).Valid σ
  meet (x y : AmbientLattice C d X) : x.Valid σ → y.Valid σ → (x ⊓ y).Valid σ
  shift_closed (x : AmbientLattice C d X) (s : ℝ) : x.Valid σ → (shift x s).Valid σ
  push (x : AmbientLattice C d X) (M : Mats Y X) (h) :
    x.Valid σ → InMats C.K M → (x.push Y M h).Valid σ
  pull (y : AmbientLattice C d Y) (M : Mats Y X) (h) :
    y.Valid σ → InMats C.K M → (y.pull X M h).Valid σ
  sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) :
    x.Valid σ → y.Valid σ → (x.sum y).Valid σ
  rescale (e : Bulk ι) (h : C.Fits d e) (x : AmbientLattice C d X) :
    x.Valid σ → (x.rescale h).Valid σ

structure PieceRules (X Y : Frame ι) : Prop where
  push (x x' : AmbientLattice C d X) (M : Mats Y X) (h) :
    gap (x.push Y M h) (x'.push Y M h) ≤ gap x x'
  pull (y y' : AmbientLattice C d Y) (M : Mats Y X) (h) :
    gap (y.pull X M h) (y'.pull X M h) ≤ gap y y'
  sum (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) :
    gap (x.sum y) (x'.sum y') = gap x x' + gap y y'
  vol_sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) :
    vol (x.sum y) = vol x + vol y
  split (z : AmbientLattice C d (X.sum Y)) :
    vol (z.push X _ (fun _ => .fst _ _)) +
      vol (z.pull Y _ (fun _ => .inr _ _)) = vol z

structure ArrowRules (X Y : Frame ι) (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) :
    Prop where
  characterized : x.Arrow y M ↔ x.merge y M = y
  comp (Z : Frame ι) (z : AmbientLattice C d Z) (N : Mats Z Y) :
    let L : Mats Z X := fun i => N i * M i
    x.merge z L ≤ (x.merge y M).merge z N ∧
    (x.Arrow y M → y.Arrow z N → (x.merge y M).merge z N = z ∧ x.Arrow z L)
  sum (S T : Frame ι) (u : AmbientLattice C d S) (v : AmbientLattice C d T) (N : Mats T S) :
    x.Arrow y M → u.Arrow v N →
    (x.sum u).Arrow (y.sum v) (fun i => fromBlocks (M i) 0 0 (N i))
  push (S T : Frame ι) (p : Mats S X) (q : Mats T Y) (hp hq) (N : Mats T S) :
    (∀ᶠ i in C.U, q i * M i = N i * p i) →
    x.Arrow y M → (x.push S p hp).Arrow (y.push T q hq) N
  pull (S T : Frame ι) (p : Mats X S) (q : Mats Y T) (hp hq) (N : Mats T S) :
    (∀ᶠ i in C.U, M i * p i = q i * N i) →
    x.Arrow y M → (x.pull S p hp).Arrow (y.pull T q hq) N

/-- Change to any larger or comparable dimension scale.
Normalization compatibility, also useful on completions. -/
structure Redivide (e : Bulk ι) (p : C.Fits d e) (X Y : Frame ι) : Prop where
  volumes (x : AmbientLattice C d X) (T : ι → ℝ)
    (h : vol x = trim C.ultra (fun i => T i / d i)) :
    vol (x.rescale p) = trim C.ultra (fun i => T i / e i)
  gaps (x z : AmbientLattice C d X) (r : ℝ) (h : gap x z = liftH r) :
    gap (x.rescale p) (z.rescale p) = liftH (r * C.ratio d e)
  sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) :
    (x.sum y).rescale p = (x.rescale p).sum (y.rescale p)
  push (x : AmbientLattice C d X) (M : Mats Y X) (h) :
    (x.push Y M h).rescale p = (x.rescale p).push Y M h
  pull (y : AmbientLattice C d Y) (M : Mats Y X) (h) :
    (y.pull X M h).rescale p = (y.rescale p).pull X M h
  join (x z : AmbientLattice C d X) :
    (x ⊔ z).rescale p = x.rescale p ⊔ z.rescale p
  meet (x z : AmbientLattice C d X) :
    (x ⊓ z).rescale p = x.rescale p ⊓ z.rescale p
  shift_comm (x : AmbientLattice C d X) (s : ℝ) :
    (shift x s).rescale p = shift (x.rescale p) s

end LedgerShop
open LedgerShop

/-- Presentation calculus: lattice part. -/
def LedgerStock : Prop :=
  Hot ∧ ∀ [Hot] (ι : Type) (C : PriceSystem ι) (d : Bulk ι) (X Y : Frame ι),
    LatticeRules C d X ∧
    (∀ σ, ClosureRules C d σ X Y) ∧
    PieceRules C d X Y ∧
    (∀ x y M, ArrowRules C d X Y x y M) ∧
    (∀ e p, Redivide C d e p X Y)

end OAI.NumberTheory.Transcendence.PeriodBounds
