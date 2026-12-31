module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Voucher

/-!
# Coupon criterion on a two-slot appointment
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

variable {H : Heart} {K : Type} (B : Bourse x y H K) (p : Duo x y v) (P : High v)
    {n : ℕ}
    {Ym : Fin n → I → Tokens} {G : Battery M}

open Cuisine

def Coupon (tick : Seat x y) (f : ∀ j, StepOp (Ym j) G) :=
  ∀ {h : ℚ}, 0 < h → ∀ q : Vtx n → Seat x y,
    (∀ u, (q u).Fits p h) →
    (∀ s t, Edge s t → Seat.Hop tick (q s) (q t)) →
    ∀ {A m E c}, Packed v.wharf.st f A m (fun t => (q t).cost) E c →
      Receipt B p P h (fun t => (q t).bracket ((strideBox f A E).obj t)) (strideBox f A E).edge

/-- All steps vouched for at either slot pay and give exact KS. -/
structure Capsule (X : Schedule M x.P.Yaw) (Y : Schedule M y.P.Yaw) : Prop where
  left {N : ℕ} {A : Fin N → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (A j) E} {w a} :
      Voucher x.wharf.st X w a f → Coupon B p P (.left w a) f
  right {N : ℕ} {A : Fin N → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (A j) E} {w b} :
      Voucher y.wharf.st Y w b f → Coupon B p P (.right w b) f
