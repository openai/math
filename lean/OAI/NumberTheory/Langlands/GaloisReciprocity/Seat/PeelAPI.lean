module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Peel calculus interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace Peeler

structure Calculus (P : S.Peeler) : Prop where

  /-- Rank of x modulo F is bounded by that of y, up to
  vanishing error. -/
  rank {F C} {x y : ∀ w, S.Ecut C w} (h : P.Rel F x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in atTop, gap (x (e + F.mass)) (S.slot C _ F) ≤ rk (y e) + ε

  /-- Lattice rules. -/
  sup {F C} {x y x' y' : ∀ w, S.Ecut C w}
    (h : P.Rel F x y) (h' : P.Rel F x' y') : P.Rel F (x ⊔ x') (y ⊔ y')
  inf {F C} {x y x' y' : ∀ w, S.Ecut C w}
    (h : P.Rel F x y) (h' : P.Rel F x' y') : P.Rel F (x ⊓ x') (y ⊓ y')
  mono {F C} {x y x' y' : ∀ w, S.Ecut C w}
      (h : P.Rel F x y) (hx : ∀ᶠ w in atTop, x' w ≤ x w)
      (hy : ∀ᶠ w in atTop, y w ≤ y' w) : P.Rel F x' y'
  approx {F C} {x y : ∀ w, S.Ecut C w}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (u v : ∀ w, S.Ecut C w), P.Rel F u v ∧
      ∀ᶠ w in atTop, gap (x w) (u w) ≤ ε ∧ gap (v w) (y w) ≤ ε) : P.Rel F x y

  /-- Peeling deletes arbitrary prefix on scalar slots. -/
  slot (F H : Profile K.G) (C : R.Bundle) :
    P.Rel F (fun w => S.slot C w (F + H)) (fun w => S.slot C w H)

  /-- Static cuts respected. -/
  static (F : Profile K.G) (C : R.Bundle) (z : C.Cut) :
    let y (w : ℝ) := S.st C w (OrderDual.toDual z)
    P.Rel F y y

  cyl {F C} {x y : ∀ w, S.Ecut C w}
    (h : P.Rel F x y) (N : R.Bundle) :
    let f (w) (z : S.Ecut C w) : S.Ecut (C.tensor N) w :=
      OrderDual.toDual ((tAssoc _ _ _).hom.push ((tRight N.gen).sub z.ofDual))
    P.Rel F (fun w => f w (x w)) (fun w => f w (y w))

  reframe {F C} {x y : ∀ w, S.Ecut C w}
    (h : P.Rel F x y) (N : R.Bundle) (j : IsoA C.gen N.gen) :
    let f (w) (z : S.Ecut C w) : S.Ecut N w :=
      OrderDual.toDual ((_ ◁ₐ j.hom).push z.ofDual)
    P.Rel F (fun w => f w (x w)) (fun w => f w (y w))

-- Emitter length in a window.
abbrev elen {v : R.Place} (z : v.Eval) {X : R.C} (x : (Sb X)ᵒᵈ) : ℝ :=
  z.len X - z.len x.ofDual.obj

structure LCalculus (P : S.Peeler) {p} (z : (S.P.place p).Eval) : Prop where
  rank {F C a b} {x y : ∀ w, S.Acut C w p a b}
    (h : P.LRel F z x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in atTop,
      elen z (x (e + F.mass))
        - elen z (x _ ⊓ S.aper C (e + F.mass) p a b F) ≤ elen z (y e) + ε

  sup {F C a b} {x y x' y' : ∀ w, S.Acut C w p a b}
    (h : P.LRel F z x y) (h' : P.LRel F z x' y') :
    P.LRel F z (x ⊔ x') (y ⊔ y')

  inf {F C a b} {x y x' y' : ∀ w, S.Acut C w p a b}
    (h : P.LRel F z x y) (h' : P.LRel F z x' y') :
    P.LRel F z (x ⊓ x') (y ⊓ y')

  mono {F C a b} {x y x' y' : ∀ w, S.Acut C w p a b}
    (h : P.LRel F z x y)
    (hx : ∀ᶠ w in atTop, elen z (x' w) ≤ elen z (x' w ⊓ x w))
    (hy : ∀ᶠ w in atTop, elen z (y w) ≤ elen z (y w ⊓ y' w)) : P.LRel F z x' y'

  /-- Specialization. -/
  sp {F C} {x y : ∀ w, S.Ecut C w} (h : P.Rel F x y) (a b : ℝ) :
    P.LRel F z (fun w => S.sp C w p a b (x w))
      (fun w => S.sp C w p a b (y w))

  /-- Static cuts, including prefix markers. -/
  static (F : Profile K.G) (C : R.Bundle) (a b : ℝ)
    (U : Sb (S.P.reduce p a b C.obj)) :
    let y (w : ℝ) : S.Acut C w p a b :=
      OrderDual.toDual (((S.P.place p).redTensor a b).lcyl (Y := C) (S.t.T w) U)
    P.LRel F z y y

  mark (F : Profile K.G) (C : R.Bundle) (a b u : ℝ) :
    P.LRel F z (fun w => S.mark C w p a b u) (fun w => S.mark C w p a b u)

/-- Rules for one pair of widths and variable (partial) peel. -/
structure Rules (P : S.Peeler) (d e : ℝ) : Prop where
  sup {F C} {x x' : S.Ecut C d} {y y' : S.Ecut C e}
    (h : P.Carries d e F x y) (h' : P.Carries d e F x' y') :
    P.Carries d e F (x ⊔ x') (y ⊔ y')
  inf {F C} {x x' : S.Ecut C d} {y y' : S.Ecut C e}
    (h : P.Carries d e F x y) (h' : P.Carries d e F x' y') :
    P.Carries d e F (x ⊓ x') (y ⊓ y')
  mono {F C} {x x' : S.Ecut C d} {y y' : S.Ecut C e}
    (h : P.Carries d e F x y) (hx : x' ≤ x) (hy : y ≤ y') :
    P.Carries d e F x' y'
  approx {F C} {x : S.Ecut C d} {y : S.Ecut C e}
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : S.Ecut C d, P.Carries d e F u y ∧
      gap x u ≤ ε) : P.Carries d e F x y

  /-- Carrying by all multipliers implies carrying by the sub-catalyst
  that vanishes on F. -/
  of_zero {C} {x : S.Ecut C d} {y : S.Ecut C e}
    (h : P.Carries d e 0 x y) (F : Profile K.G) :
    P.Carries d e F x y
  slot (F H : Profile K.G) (C : R.Bundle)
    (hf : F.mass ≤ d - e) (hh : H.mass < e) (hj : H.Jordan) :
    P.Carries d e F (S.slot C d (F + H)) (S.slot C e H)
  static (F : Profile K.G) (C : R.Bundle) (z : C.Cut) :
    let y (w : ℝ) := S.st C w (OrderDual.toDual z)
    P.Carries d e F (y d) (y e)
  cyl {F C} {x : S.Ecut C d} {y : S.Ecut C e}
    (h : P.Carries d e F x y) (N : R.Bundle) :
    let f (w) (z : S.Ecut C w) : S.Ecut (C.tensor N) w :=
      OrderDual.toDual ((tAssoc _ _ _).hom.push ((tRight N.gen).sub z.ofDual))
    P.Carries d e F (f _ x) (f _ y)
  reframe {F C} {x : S.Ecut C d} {y : S.Ecut C e}
    (h : P.Carries d e F x y) (N : R.Bundle) (j : IsoA C.gen N.gen) :
    let f (w) (z : S.Ecut C w) : S.Ecut N w :=
      OrderDual.toDual ((_ ◁ₐ j.hom).push z.ofDual)
    P.Carries d e F (f _ x) (f _ y)

end Peeler

/-- Global theorem interface: peel relations have calculus rules. -/
class PeelAPI : Prop where
  rules {R : Arith} {K : Sky} [Arith.Ambient R]
    {S : Seat R K} {P : S.Peeler} {d e : ℝ} :
    S.Valid → P.Valid → 0 < e → e ≤ d → P.Rules d e
  calculus {R : Arith} {K : Sky} [Arith.Ambient R]
    {S : Seat R K} {P : S.Peeler} :
    S.Valid → P.Valid → P.Calculus
  lcalculus {R : Arith} {K : Sky} [Arith.Ambient R]
    {S : Seat R K} {P : S.Peeler}
    (hs : S.Valid) (hv : P.Valid) {p} (hp : p ∈ S.m.retained)
    (z : (S.P.place p).Eval) : P.LCalculus z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
