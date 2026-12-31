module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides

/-!
# Slot fusion laws for P8 inverse transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
open scoped Ac
open ArithmeticIntersections Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

variable (Q) (m : Map R S) (K : S.Bundle)

abbrev plus (A : ETape P L) : ETape Q L := (A.map m Q).amplify K

def home (A : ETape P L) (X : Box L) (w : ℝ)
    (x : (A.S X w).Cut) : ((plus Q m K A).S X w).Cut :=
  (tLeft K.gen).sub (m.g.sub x)

def coeff (A : ETape P L) (X : Box L) (w : ℝ)
    (x : K.Cut) : ((plus Q m K A).S X w).Cut :=
  (tRight (m.g (A.S X w).gen)).sub x

def spot (A : ETape P L) (X : Box L) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (x : Sb (P.reduce p a b (A.S X w).obj)) :
    Sb (Q.reduce p a b ((plus Q m K A).S X w).obj) :=
  (Q.place p).rgt a b K _ <|
    (m.reduceHom (P.place p) (Q.place p) a b _).push (m.c.sub x)

/-- Objectwise slot fusion isomorphisms only at width zero.
`I` belongs to `A` and `J` to `B`. -/
abbrev Swap (t : Terrain) (I J : S.Bundle) (A B : ETape P L) :=
  ∀ X : t.Frame L, IsoA ((plus Q m J A).S X 0).obj ((plus Q m I B).S X 0).obj

variable {Q m} {I J : S.Bundle} {A B : ETape P L} (f : Swap Q m t I J A B)

def Swap.symm : Swap Q m t J I B A := fun X => (f X).symm

abbrev Swap.generic (X : t.Frame L) :=
  ((plus Q m J A).S X 0).map ((plus Q m I B).S X 0) (f X).hom

/-- Cut imported to left slot from right. -/
def Swap.foreign (X : t.Frame L) (y : (B.S X 0).Cut) :=
  (f.generic X).pull (home Q m I B X 0 y)

/-- Local cut imported to left slot from right. -/
def Swap.far (X : t.Frame L) (p : Nat.Primes) (a b : ℝ)
    (y : Sb (P.reduce p a b (B.S X 0).obj)) :=
  ((Q.reduce p a b).map (f X).hom).pull (spot Q m I B X 0 p a b y)

/-- Laws for a single orientation of slot fusion. -/
structure Swap.Laws : Prop where
  res {X Y : t.Frame L} :
    Y ≤ X →
    (f Y).hom ≫ₐ (plus Q m I B).res X Y 0 =
      (plus Q m J A).res X Y 0 ≫ₐ (f X).hom
  cross {X Y : t.Frame L} {p i a b} :
    Cross p i X.val Y.val a b →
    (Q.reduce p a b).map (f Y).hom ≫ₐ (plus Q m I B).cross p X Y 0 a b =
      (plus Q m J A).cross p X Y 0 a b ≫ₐ (Q.reduce p a b).map (f X).hom
  fixed (y : Glyph t B) (hy : y.Pure .full) (X : t.Frame L) :
    Fixed (plus Q m J A) X 0 (f.foreign X (y X 0))
  backed (y : Glyph t B) (hy : y.Pure .full) (hy' : y.Backed .full) :
    ∃ z : J.Cut, J.Clear z ∧ ∀ X : t.Frame L,
      f.foreign X (y X 0) = coeff Q m J A X 0 z
  product {x : Glyph t A} {y : Glyph t B} {α β}
      (hx : Uniform x α) (hy : Uniform y β) (X : t.Frame L) :
    rk (home Q m J A X 0 (x X 0) ⊓ f.foreign X (y X 0)) =
      α * β * (B.mult * A.mult * X.val.mass)
  local_product {p} {x : Test t A p} {y : Test t B p} {α β}
      (hx : Local x α) (hy : Local y β) (hy' : Flat y)
      (X : t.Frame L) {a b} (hle : a ≤ b) :
    (Q.place p).len
        (spot Q m J A X 0 p a b (x X 0 a b) ⊓ f.far X p a b (y X 0 a b)).obj =
      (∫ e, α e * β e ∂(P.place p).law) * ((b-a) * (B.mult * A.mult * X.val.mass))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
