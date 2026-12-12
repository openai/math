module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders.Products

/-!
# The full band convention, without a fixed pad

*Arithmetic estimates* §E8 (also for *p-adic Schanuel*). Credits as in FullBand.Core.
There we work with fixed m,T,l,u, as suggested by
L9642, L9669, L9715, L9237, L10754.
And packaged `FullBand` objects, very convenient for applications.

Here: allow varying cap intervals (within a fixed bound),
varying rank (even unbounded; keeping it fixed
in assertions about uniform tails).
No applications need this variant;
we include in case of ambiguity of scope.

We're deliberately minimal. *Use the full band convention directly!*
For any macro calculation, take arbitrary inner ultrafilters (and
if desired scope to radii past a given threshold at each k —
handy to have that inequality everywhere), and just work in
finite-register macro order on that deeper batch. So as to
apply §D results verbatim. Circuit approximation is already
done at fixed k, as are finite-register results in complete
generality (even varying caps). So the key link is the
fundamental dictionary for numeric comparisons with outer
quantities, giving applicability to that convention and robustness,
without a new quotient theory or new machinery.
Some overlap with the corresponding formulas in FullBand.

Scope like L9237. For brevity we work with sequences
of everywhere-localized pad points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Printing

open Filter LimitStates LimitOrders
open scoped Alphabet

variable {α : Type}

def Room (t : α → Therm) := ∃ l u, ∀ i, l ≤ (t i).l ∧ (t i).u ≤ u

variable [Digit]

abbrev Paint (B : Batch α) (t : α → Therm) (I : α → Type)
    [∀ i, Finite (I i)] := ∀ i, StateSpace (B.arena i) (t i) (I i)

abbrev Panels (I : α → Type) := ∀ i, DigitBand (I i)

abbrev PanelLabels {I : α → Type} (X : Panels I) (i : α) := Labels (X i)

abbrev Plates (B : Batch α) (I : α → Type) := ∀ i, StateSpace.Reel (B.arena i) (I i)

variable {B : Batch α} {t : α → Therm} {I : α → Type} [∀ i, Finite (I i)]

namespace Paint

def spot (x : Paint B t I) (X : Panels I) : Raw B (PanelLabels X) :=
  fun i => (x i).restrict (X i)

def Localized (x : Paint B t I) := ∀ i, (x i).Localized

def length (x : Paint B t I) := B.eval fun i => (x i).length

def sq (x y : Paint B t I) := B.eval fun i => dist (x i) (y i) ^ 2

def count (x : Paint B t I) (s : α → ℝ) (y : Paint B t I) :=
  B.eval fun i => ((x i).Ds (s i) (y i)).toReal

def D (x y : Paint B t I) := x.count 0 y

def act (g : ∀ i, Matrix (I i) (I i) ℝ) (x : Paint B t I) : Paint B t I :=
  fun i => (x i).act (g i)

def sign (x : Paint B t I) : Paint B t I := by classical exact x.act (fun _ => -1)

structure Live (x : Paint B t I) : Prop where
  localized : x.Localized
  self : x.D x = 0
  sign : x.sign.D x = 0

def Proxy (x : Paint B t I) (p : Plates B I) := ∀ i, (x i).Proxy (p i)

def plate (x : Paint B t I) : Plates B I := fun i => (x i).rho

end Paint

/-- Macroscopic calculation at arbitrary choice of inner ultrafilters. -/
structure Format (α : Type) where
  inner : Inner α
  start : α → ℕ

namespace Format

variable (f : Format α)

abbrev book (B : Batch α) := B.deepIn f.inner

def radius (j : α × ℕ) := max j.2 (f.start j.1)

def layout (I : α → Type) : Panels (fun (j : α × ℕ) => I j.1) :=
  fun j => radial (f.radius j)

def imprint (p : Plates B I) : Raw (f.book B) (PanelLabels (f.layout I)) :=
  fun j => p j.1 (f.radius j)

def copy (x : Paint B t I) := f.imprint x.plate

abbrev full [Arena.Facts] (x : Paint B t I) := (f.copy x).obj

end Format

structure Table [Arena.Facts] (B : Batch α) (t : α → Therm) (I : α → Type)
    [∀ i, Finite (I i)] (f : Format α) : Prop where
  count {x y : Paint B t I} {p q} (xp : x.Proxy p) (yq : y.Proxy q)
    (s : α → ℝ) (h : ∀ i, 0 ≤ s i) :
    (slide (fun j => -s j.1) (f.imprint p)).D (f.imprint q) =
      B.belowIn f.inner (x.count s y)
  D {x y : Paint B t I} {p q} (xp : x.Proxy p) (yq : y.Proxy q) :
    (f.imprint p).D (f.imprint q) = B.belowIn f.inner (x.D y)
  sign {x y : Paint B t I} {p q} (xp : x.Proxy p) (yq : y.Proxy q) :
    Raw.defect (fun _ a => -a) (f.imprint q) (f.imprint p) = B.belowIn f.inner (x.sign.D y)
  length {x y : Paint B t I} {p q} (xp : x.Proxy p) (yq : y.Proxy q) :
    (f.imprint p).length - (f.imprint q).length = B.belowIn f.inner (x.length - y.length)
  sq {x y : Paint B t I} {p q} (xp : x.Proxy p) (yq : y.Proxy q) :
    (f.imprint p).sq (f.imprint q) = B.belowIn f.inner (x.sq y)
  live {x : Paint B t I} {p} (xp : x.Proxy p) :
    (f.imprint p).Live ↔ x.Live
  shows {x : Paint B t I} {p} (xp : x.Proxy p) (hx : x.Live) :
    (f.imprint p).Shows (f.full x)
  le {x y : Paint B t I} (hx : x.Live) (hy : y.Live) :
    f.full x ≤ f.full y ↔ x.D y = 0

  -- Restriction, GL, Maxwell
  spot {x : Paint B t I} (hx : x.Live) (X) : (x.spot X).Live
  spot_le {x y : Paint B t I} (hx : x.Localized) (hy : y.Localized) (X) :
    (x.spot X).D (y.spot X) ≤ x.D y
  act [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {g : ∀ i, Matrix (I i) (I i) ℝ}
    (hg : ∀ i, (g i).det ≠ 0) :
    (∀ x : Paint B t I, x.Live → (x.act g).Live) ∧
    ∀ x y : Paint B t I, ∀ s, (∀ i, 0 ≤ s i) →
      (x.act g).count s (y.act g) = x.count s y
  maxwell {x : Paint B t I} (hx : x.Localized) (m : ∀ i, (x i).RMaxwell) (n : ℕ)
    (size : ∀ i, Nat.card (I i) = n) : x.Live

/-- Numeric dictionary for the full band convention, varying parameters. -/
structure Flats : Prop where
  rules [Digit] [Arena.Facts] {α : Type} (B : Batch α) [B.VanishingBatch]
    (t : α → Therm) (h : Room t) (I : α → Type) [∀ i, Finite (I i)]
    (f : Format α) : Table B t I f
  cutoff [Digit] [Arena.Facts] {A : Arena} {X : Type} [AddCommGroup X]
    {t : Therm} {x y : A X} {s : ℝ} (hx : Arena.Caps t.l t.u x)
    (hy : Arena.Caps t.l t.u y) (hs : t.width ≤ s) :
    Arena.D (A.shift x (-s)) y = 0

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Printing
