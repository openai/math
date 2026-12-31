module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Span
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Tiny

/-!
# Finite wiring for slot fusion

Fix width and radix prime. A `Pin` is an auxiliary bundle with integral arrow
into a coefficient-times-slot. Across a margin there is a link `g` between
pins of opposite orientation. Wiring laws are the numerical and arrow
properties of these links used for fusion in the ultralimit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}

structure Pin (C S : R.Bundle) where
  Q : R.Bundle
  k : Mor Q.obj (C.obj ⊗ₒ S.obj)

namespace Pin

variable {C S : R.Bundle} (a : Pin C S)

abbrev kG := a.Q.map (C.tensor S) a.k

def read (x : S.Cut) : a.Q.Cut := a.kG.pull ((tLeft C.gen).sub x)

def view (v : R.Place) (s t : ℝ) (x : Sb (v.reduce s t S.obj)) :
    Sb (v.reduce s t a.Q.obj) :=
  ((v.reduce s t).map a.k).pull (v.rgt s t C S x)

end Pin

/-- Integral link of auxiliary bundles of pins. -/
abbrev Link {C S C' S' : R.Bundle} (a : Pin C S) (b : Pin C' S') :=
  Mor a.Q.obj b.Q.obj

namespace Link

variable {C S C' S' : R.Bundle} {a : Pin C S} {b : Pin C' S'} (g : Link a b)

def other (y : S'.Cut) : a.Q.Cut := (a.Q.map b.Q g).pull (b.read y)

def far (v : R.Place) (s t : ℝ) (y : Sb (v.reduce s t S'.obj)) :
    Sb (v.reduce s t a.Q.obj) :=
  ((v.reduce s t).map g).pull (b.view v s t y)

variable {C₂ S₂ C₂' S₂' : R.Bundle} {a₂ : Pin C₂ S₂} {b₂ : Pin C₂' S₂'} (g₂ : Link a₂ b₂)

/-- Two end arrows lift to arrows on pins, commuting with these links. -/
def Square (f : Mor (C.obj ⊗ₒ S.obj) (C₂.obj ⊗ₒ S₂.obj))
    (f' : Mor (C'.obj ⊗ₒ S'.obj) (C₂'.obj ⊗ₒ S₂'.obj)) : Prop :=
  ∃ l r, l ≫ₐ a₂.k = a.k ≫ₐ f ∧ r ≫ₐ b₂.k = b.k ≫ₐ f' ∧ g ≫ₐ r = l ≫ₐ g₂

def WindowSquare (v : R.Place) (s t : ℝ)
    (f : Mor (v.reduce s t (C.obj ⊗ₒ S.obj)) (v.reduce s t (C₂.obj ⊗ₒ S₂.obj)))
    (f' : Mor (v.reduce s t (C'.obj ⊗ₒ S'.obj)) (v.reduce s t (C₂'.obj ⊗ₒ S₂'.obj))) : Prop :=
  let F := v.reduce s t
  ∃ l r, l ≫ₐ F.map a₂.k = F.map a.k ≫ₐ f ∧ r ≫ₐ F.map b₂.k = F.map b.k ≫ₐ f' ∧
    F.map g ≫ₐ r = l ≫ₐ F.map g₂

end Link

/-- Wiring at a fixed width, for all tapes and tiny boxes D,E. -/
structure Wire (t : Terrain) (P : PrimePlaces R) (L u : ℝ) where
  pin (A B : ETape P L) (D X : t.Frame L) : Pin (B.T u) (A.S X 0)
  link (A B : ETape P L) (D E X Y : t.Frame L) : Link (pin A B D X) (pin B A E Y)

namespace Wire

variable {u : ℝ}

structure PinGood (w : Wire t P L u) (A B : ETape P L) (D X : t.Frame L) : Prop where
  monic : (w.pin A B D X).kG.Monic
  rank : (w.pin A B D X).Q.rank = B.mult * D.val.mass * (A.mult * X.val.mass)
  deg : (w.pin A B D X).Q.deg =
    B.mult * D.val.mass * (A.S X u).deg + A.mult * X.val.moment * (B.S D u).deg

structure Compatible (w : Wire t P L u) (A B : ETape P L) (D E X Y : t.Frame L) : Prop where
  res {X' Y'} : Buffer X' D Y' → X ≤ X' → Y ≤ Y' →
    (w.link A B D E X Y).Square (w.link A B D E X' Y')
      ((B.T u).obj ◁ₐ A.res X' X 0) ((A.T u).obj ◁ₐ B.res Y' Y 0)
  cross {X' Y' p i a b} : Buffer X' D Y' →
    Cross p i X'.val X.val a b → Cross p i Y'.val Y.val a b →
    (w.link A B D E X Y).WindowSquare (w.link A B D E X' Y') (P.place p) a b
      ((A.amplify (B.T u)).cross p X' X 0 a b)
      ((B.amplify (A.T u)).cross p Y' Y 0 a b)
  natural {A'} (hA' : ETape.Valid A') (f : Hom A A') :
    (w.link A B D E X Y).Square (w.link A' B D E X Y)
      ((B.T u).obj ◁ₐ f.slot X 0) (f.tape u ▷ₐ (B.S Y 0).obj)
  interleave {F Z : t.Frame L} : F.val.mass < u → Next E F → Buffer Y E Z → X ≤ Z →
    w.link A B D E X Y ≫ₐ w.link B A E F Y Z ≫ₐ (w.pin A B F Z).k =
      (w.pin A B D X).k ≫ₐ (B.T u).obj ◁ₐ A.res Z X 0

structure Cuts (w : Wire t P L u) (r : Nat.Primes)
    (A B : ETape P L) (D E X Y : t.Frame L) : Prop where
  fixed {y : Glyph t B} (hy : y.Pure .full) :
    Fixed (A.amplify (B.T u)) X 0
      ((w.pin A B D X).kG.push ((w.link A B D E X Y).other (y Y 0)))
  backed {y : Glyph t B} (hy : y.Pure .full)
      {ρ c} (hc : y.Backing .full ρ c) :
    (w.pin A B D X).kG.push ((w.link A B D E X Y).other (y Y 0)) ≤
      (tRight (A.S X 0).gen).sub (c u)
  product {x : Glyph t A} {y : Glyph t B} {α β}
      (hx : Uniform x α) (hy : Uniform y β) :
    let U := (w.pin A B D X).read (x X 0)
    let W := (w.link A B D E X Y).other (y Y 0)
    Balance ((1-α) * (1-β)) (1-β) (w.pin A B D X).Q.rank (rk (U ⊔ W)) (rk W)
  window {p} (hne : r ≠ p) {x : Test t A p} {y : Test t B p} {α β}
      (hx : Local x α) (hy : Local y β) (hy' : Flat y) {a b} (hle : a ≤ b) :
    let v := P.place p
    let U := (w.pin A B D X).view v a b (x X 0 a b)
    let W := (w.link A B D E X Y).far v a b (y Y 0 a b)
    Balance (∫ e, (1-α e) * (1-β e) ∂v.law) (∫ e, 1-β e ∂v.law)
      ((b-a) * (w.pin A B D X).Q.rank) (v.len (U ⊔ W).obj) (v.len W.obj)

structure Good (w : Wire t P L u) (r : Nat.Primes) : Prop where
  pin {A B} {D : t.Frame L} : ETape.Valid A → ETape.Valid B → D.val.mass < u → ∀ X, w.PinGood A B D X
  link {A B} {D E : t.Frame L} : ETape.Valid A → ETape.Valid B → D.val.mass < u → E.val.mass < u →
    Next D E → ∀ {X Y}, Buffer X D Y → w.Compatible A B D E X Y ∧ w.Cuts r A B D E X Y

end Wire

/-- Availability of wiring for any width and auxiliary prime. -/
def Wiring (t : Terrain) (P : PrimePlaces R) (L : ℝ) : Prop :=
  ∀ {u}, 0 < u → ∀ r, ∃ w : Wire t P L u, w.Good r

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
