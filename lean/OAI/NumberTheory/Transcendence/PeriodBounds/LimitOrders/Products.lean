module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders.Order
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Tensor
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle

/-!
# Products, shifts, arrows

*Arithmetic estimates* §D7 statements. Credits as in Line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter LimitStates
open scoped Alphabet

universe u

section

variable [Digit] [Arena.Facts] {ι : Type u} {B : Batch ι} {X Y Z : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

/-- A bounded temperature sequence. -/
def Tempered (B : Batch ι) (s : ι → ℝ) : Prop :=
  ∃ l u, ∀ᶠ i in B.U, l ≤ s i ∧ s i ≤ u

def slide (s : ι → ℝ) (x : Raw B X) : Raw B X :=
  fun i => (B.arena i).shift (x i) (s i)

/-- Shift by `s`. Used for bounded temperatures. -/
def liftBy (s : ι → ℝ) (a : Obj B X) : Obj B X :=
  (slide s a.rep).obj

def heat (B : Batch ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    (s : ι → ℝ) : Obj B X :=
  Raw.obj (B := B) fun i => (B.arena i).anchor (X i) (s i)

variable (B X Y Z)

structure Moves : Prop where
  -- Shifts
  slide_ok (s : ι → ℝ) (hs : Tempered B s) (a : Obj B X) (x : Raw B X) :
    x.Shows a → (slide s x).Shows (liftBy s a)
  fixed (t : ℝ) (a : Obj B X) : liftBy (fun _ => t) a = a.shift t
  slide_zero (a : Obj B X) : liftBy 0 a = a
  slide_twice (s t : ι → ℝ) (hs : Tempered B s) (ht : Tempered B t)
      (a : Obj B X) :
    liftBy t (liftBy s a) = liftBy (s+t) a
  slide_e (s : ι → ℝ) (hs : Tempered B s)
      (f : ∀ i, X i →+ Y i) (a : Obj B X) (b : Obj B Y) :
    Obj.defect (fun i => f i) (liftBy s a) (liftBy s b) =
      Obj.defect (fun i => f i) a b
  slide_iso (s : ι → ℝ) (hs : Tempered B s) :
    ∃ e : Obj B X ≃o Obj B X, ∀ a, e a = liftBy s a
  warmer (s : ι → ℝ) (hs : Tempered B s) (a : Obj B X) :
    (∀ᶠ i in B.U, 0 ≤ s i) → a ≤ liftBy s a

  -- Anchors, even with varying temperature
  heat_ok (s : ι → ℝ) (hs : Tempered B s) :
    Raw.Shows (fun i => (B.arena i).anchor (X i) (s i)) (heat B X s)
  heat_mono (s t : ι → ℝ) (hs : Tempered B s) (ht : Tempered B t) :
    (∀ᶠ i in B.U, s i ≤ t i) → heat B X s ≤ heat B X t
  sandwich (l u : ι → ℝ) (hl : Tempered B l) (hu : Tempered B u)
      (a : Obj B X) (x : Raw B X) :
    x.Shows a → (∀ᶠ i in B.U, Arena.Caps (l i) (u i) (x i)) →
      heat B X l ≤ a ∧ a ≤ heat B X u
  heat_slide (s t : ι → ℝ) (hs : Tempered B s) (ht : Tempered B t) :
    liftBy t (heat B X s) = heat B X (s+t)

  -- Group isomorphisms
  rename_by (e : ∀ i, X i ≃+ Y i) (a : Obj B X) :
    ∃ a' : Obj B Y,
      (∀ x : Raw B X, x.Shows a →
        Raw.Shows (fun i => run (e i).toEquiv (x i)) a') ∧
      ∀ b, Sends (fun i => e i) a b ↔ Sends (fun _ => id) a' b
  sign (a : Obj B X) (x : Raw B X) :
    x.Shows a → Raw.Shows (fun i => run (Equiv.neg _) (x i)) a

  -- Products and arrows
  tensor (a : Obj B X) (b : Obj B Y) (x : Raw B X) (y : Raw B Y) :
    x.Shows a → y.Shows b → (x.pack y).Shows (a.pack b)
  compose (a : Obj B X) (b : Obj B Y) (c : Obj B Z)
      (f : ∀ i, X i →+ Y i) (g : ∀ i, Y i →+ Z i) :
    Sends (fun i => f i) a b → Sends (fun i => g i) b c →
      Sends (fun i x => g i (f i x)) a c
  zero_map (a : Obj B X) (b : Obj B Y) :
    Sends (fun _ _ => 0) a b
  add_map (a : Obj B X) (b : Obj B Y) (f g : ∀ i, X i →+ Y i) :
    Sends (fun i => f i) a b → Sends (fun i => g i) a b →
      Sends (fun i x => f i x + g i x) a b
  neg_map (a : Obj B X) (b : Obj B Y) (f : ∀ i, X i →+ Y i) :
    Sends (fun i => f i) a b → Sends (fun i x => -f i x) a b
  column (a : Obj B X) (b : Obj B Y) (c : Obj B Z)
      (f : ∀ i, X i →+ Y i) (g : ∀ i, X i →+ Z i) :
    Sends (fun i => f i) a b → Sends (fun i => g i) a c →
      Sends (fun i x => (f i x, g i x)) a (b.pack c)
  row (a : Obj B X) (b : Obj B Y) (c : Obj B Z)
      (f : ∀ i, X i →+ Z i) (g : ∀ i, Y i →+ Z i) :
    Sends (fun i => f i) a c → Sends (fun i => g i) b c →
      Sends (fun i (p : X i × Y i) => f i p.1 + g i p.2) (a.pack b) c
  parts (a : Obj B X) (b : Obj B Y) :
    Sends (fun _ x => (x, 0)) a (a.pack b) ∧
    Sends (fun _ y => (0, y)) b (a.pack b) ∧
    Sends (fun _ => Prod.fst) (a.pack b) a ∧
    Sends (fun _ => Prod.snd) (a.pack b) b

end

/-- *Arithmetic estimates* §D7 products, shifts, arrows (binary rows/columns here). -/
def Operations : Prop := Arena.Facts ∧
  ∀ [Digit] [Arena.Facts] (ι : Type u) (B : Batch ι)
    (X Y Z : ι → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)],
    Moves B X Y Z

/-! ## Multi-block operations -/

section

variable [Digit] [Arena.Facts] {ι : Type u} {B : Batch ι}

section

variable {J K : Type}
variable {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]
variable {Y : K → ι → Type} [∀ k i, AddCommGroup (Y k i)] [∀ k i, Alphabet (Y k i)]
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

/-- Product of objects. As Obj.packPi; same formula here
to avoid importing more of the macroscopic calculus. -/
def tray [Finite J] (a : ∀ j, Obj B (X j)) : Obj B (fun i => ∀ j, X j i) :=
  Raw.obj fun i => packPi (fun j => (a j).rep i)

variable (B X Y Z)
variable [Fintype J] [Fintype K]

/-- Fixed (finite) size. -/
structure Blocking : Prop where
  product (a : ∀ j, Obj B (X j)) (x : ∀ j, Raw B (X j)) :
    (∀ j, (x j).Shows (a j)) →
    Raw.Shows (fun i => packPi (fun j => x j i)) (tray a)
  row (a : ∀ j, Obj B (X j)) (c : Obj B Z)
      (f : ∀ j i, X j i →+ Z i) :
    (∀ j, Sends (fun i => f j i) (a j) c) →
    Sends (fun i p => ∑ j, f j i (p j)) (tray a) c
  column (c : Obj B Z) (a : ∀ j, Obj B (X j))
      (f : ∀ j i, Z i →+ X j i) :
    (∀ j, Sends (fun i => f j i) c (a j)) →
    Sends (fun i p j => f j i p) c (tray a)
  matrix (a : ∀ j, Obj B (X j)) (b : ∀ k, Obj B (Y k))
      (f : ∀ k j i, X j i →+ Y k i) :
    (∀ k j, Sends (fun i => f k j i) (a j) (b k)) →
    Sends (fun i p k => ∑ j, f k j i (p j)) (tray a) (tray b)

end

variable (B) {J : ι → Type} [∀ i, Fintype (J i)]
variable (X : ∀ i, J i → Type) [∀ i j, AddCommGroup (X i j)]
variable (Y : ι → Type) [∀ i, AddCommGroup (Y i)]

/-- Even growing row/column: sufficient condition for vanishing.
And object criterion for packing, given common caps. -/
structure Growing (x : ∀ i j, B.arena i (X i j)) : Prop where
  row (y : Raw B Y) (f : ∀ i j, X i j →+ Y i) :
    (B.eval fun i => ∑ j, Arena.defect (f i j) (x i j) (y i)) = 0 →
    Raw.defect (fun i p => ∑ j, f i j (p j)) (fun i => packPi (x i)) y = 0
  column (y : Raw B Y) (f : ∀ i j, Y i →+ X i j) :
    (B.eval fun i => ∑ j, Arena.defect (f i j) (y i) (x i j)) = 0 →
    Raw.defect (fun i p j => f i j p) y (fun i => packPi (x i)) = 0
  product (l t : ℝ) (p : l ≤ t) (hc : ∀ᶠ i in B.U, ∀ j, Arena.Caps l t (x i j)) :
    Raw.Live (B := B) (fun i => packPi (x i)) ↔
      ((B.eval fun i => ∑ j, Arena.defect id (x i j) (x i j)) = 0 ∧
        (B.eval fun i => ∑ j, Arena.defect Neg.neg (x i j) (x i j)) = 0)

end

/-- *Arithmetic estimates* §D7 block arrows. -/
def Matrices : Prop := Arena.Facts ∧
  ∀ [Digit] [Arena.Facts] (ι : Type u) (B : Batch ι),
    (∀ (J K : Type) [Fintype J] [Fintype K]
      (X : J → ι → Type) [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]
      (Y : K → ι → Type) [∀ k i, AddCommGroup (Y k i)] [∀ k i, Alphabet (Y k i)]
      (Z : ι → Type) [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)],
      Blocking B X Y Z) ∧
    (∀ (J : ι → Type) [∀ i, Fintype (J i)]
      (X : ∀ i, J i → Type) [∀ i j, AddCommGroup (X i j)]
      (Y : ι → Type) [∀ i, AddCommGroup (Y i)] (x : ∀ i j, B.arena i (X i j)),
      Growing B X Y x)

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders
