module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Core
public import Mathlib.Algebra.Algebra.Pi

/-!
# Coupons and future clearance

A coupon is an operator of the stated order, certified by ink: if the
ink is shown, the operator displays with that order. Lower means that
on any future wire, the operator can be traded against an independent
coupon. Trading lets us compose lower bounds on operators which need not
commute. When both directions bounded we can get one display of both.

-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}

variable {X Y : L.Spool}
@[expose] public section

/-- Operator field (usually on safe poses). -/
abbrev Op (ι : Type) (X : L.Spool) := ι → X.End

/-- Apply map to fields pointwise. -/
def onOp {R S : Type} [Ring R] [Ring S] {k : Type} [Field k] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : (ι → R) →ₐ[k] (ι → S) :=
  AlgHom.pi fun i => f.comp (Pi.evalAlgHom _ _ i)

/-- Tensor inclusions and composites. -/
inductive Later : {X Y : L.Spool} → (X.End →ₐ[B.k] Y.End) → Prop
| id (X : L.Spool) : Later (X := X) (Y := X) (.id _ _)
| wr {X Y Z : L.Spool} {f : X.End →ₐ[B.k] Y.End} : Later f → Z.Pos → Later ((Y.wr Z).comp f)
| wl {X Y Z : L.Spool} {f : X.End →ₐ[B.k] Y.End} : Later f → Z.Pos → Later ((Z.wl Y).comp f)


variable {R P : Type} [Ring R] [Algebra B.k R]

/-- Market for operator fields on live spools. -/
structure Market (L : T.Level) (ι R P : Type) [Ring R] [Algebra B.k R] where
  cash (X : L.Spool) : Submonoid (Op ι X)
  placed (X : L.Spool) : Set (X.End →ₐ[B.k] R)
  shown : Set (ι → R)
  sale : (ι → R) → P → Prop

namespace Market

variable (m : Market L ι R P)

/-- A coupon on Y independent of a set s of spectators.
Use negative orientation: the coupon is the inverse of v. -/
def Voucher (s : Set (Op ι Y)) (v : (Op ι Y)ˣ) (p : P) : Prop :=
  ∃ I : Set (Op ι Y), I ⊆ m.cash Y ∧
    (∀ i ∈ I, ∀ j ∈ I, Commute i j) ∧ (∀ i ∈ I, Commute i (v : Op ι Y)) ∧
    (∀ a ∈ s, (∀ i ∈ I, Commute a i) ∧ Commute a (v : Op ι Y)) ∧
    (∀ f ∈ m.placed Y, Set.MapsTo (onOp f) I m.shown → m.sale (onOp f (v⁻¹).val) p)

/-- Clearance against an independent coupon. -/
def Trade (x : Op ι X) (p : P) : Prop :=
  ∃ (Y : L.Spool) (f : X.End →ₐ[B.k] Y.End) (v : (Op ι Y)ˣ), Later f ∧
    m.Voucher (Set.range (onOp f)) v p ∧ onOp f x * v.val ∈ m.cash Y

/-- Order lower bound. -/
def Lower (x : Op ι X) (p : P) : Prop :=
  ∀ ⦃Y : L.Spool⦄ ⦃f : X.End →ₐ[B.k] Y.End⦄, Later f → m.Trade (onOp f x) p

structure Valid [AddCommMonoid P] [LE P] : Prop where
  cashWr (X Y : L.Spool) :
    Set.MapsTo (onOp (ι := ι) (X.wr Y)) (m.cash X) (m.cash (X.tensor Y))
  cashWl (X Y : L.Spool) :
    Set.MapsTo (onOp (ι := ι) (X.wl Y)) (m.cash Y) (m.cash (X.tensor Y))
  placedWr {X Y : L.Spool} {f} : Y.Pos → f ∈ m.placed (X.tensor Y) →
    f.comp (X.wr Y) ∈ m.placed X
  placedWl {X Y : L.Spool} {f} : X.Pos → f ∈ m.placed (X.tensor Y) →
    f.comp (X.wl Y) ∈ m.placed Y
  one : m.sale 1 0
  shownSale {x} : x ∈ m.shown → m.sale x 0
  mul {x y p q} : m.sale x p → m.sale y q → m.sale (x * y) (p + q)
  mono {x p q} : m.sale x p → q ≤ p → m.sale x q
  display {X : L.Spool} : X.Pos → ∀ s : Set (Op ι X), s ⊆ m.cash X →
    (∀ a ∈ s, ∀ b ∈ s, Commute a b) → ∃ f ∈ m.placed X, Set.MapsTo (onOp f) s m.shown

end Market
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
