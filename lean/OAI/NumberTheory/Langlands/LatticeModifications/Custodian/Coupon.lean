module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar

/-!
# Coupons

* A `Coupon` is a yearly tenant paying a fee in almost all eras.
  Trim criterion: almost no deficiency in the *annual* price plate.
* `Flame`: warming criterion at a context fee, when the payer can absorb
  the context with a margin.
* `Glazed`: criterion for Flame via griddles.
* `Toll`: year revenue criterion surviving small trims.

`CouponKit` gives the implications:

* Glazed → Flame
* Flame → Toll (at arbitrary Live payer fees now)
* Coupon existence and raising
* Annual earnings for coupons using Flame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian


open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type}

/-- Yearly battery paired with the parameter wire. -/
abbrev cell (B : I → Tokens) (F : Battery M) : Battery M :=
  fun i => M.V i (B i) ⊗ₒ F i

namespace Calendar
variable (q : Calendar s h O H S T J)

abbrev sliceBattery (F : Battery M) (t : T) : Wire (q.gears t) :=
  fun r => F (q.when_ t r)

section
variable (j : H) (B : I → Tokens)

/-- Yearly trim paying era-wise (battery-powered). -/
def Pays (b : O.Fee) (F : Battery M) (U : h.Cuts (cell B F)) : Prop :=
  ∀ᶠ t in q.u.f, ∃ U',
    ((q.reg B t).wr (q.sliceBattery F t)).Pays (q.fee j b t) U' ∧
    ∀ᶠ r in (q.v t).f, Sync (q.gears t r).c.Cut (U (q.when_ t r)) (U' r)

def shortfall (b : O.Fee) (F : Battery M) (U : h.Cuts (cell B F)) (i : I) : ℝ :=
  gap ((q.panel j b).withWr B F i) (U i)

/-- Tenant trim certificate. -/
def Coupon (b : O.Fee) (x : Button M B) : Prop :=
  ∃ (F : Battery M) (U : h.Cuts (cell B F)),
    (∀ᶠ i in s.U.f, Tenant (holders h i) (F i) (U i) (x i)) ∧
    q.Pays j B b F U ∧
    (q.coin B).pays (q.shortfall j B b F U) 0
end

/-- Extra width cushion available when moving from X using Y. -/
def Cushion (O : Orchard σ) (x y : σ → ℝ) (a b : O.Fee) : Prop :=
  ∃ m : ℝ, 1 ≤ m ∧ ∀ᶠ v in 𝓝 (x,y),
    O.weak v.2 b ∧ O.weak (m • v.2 - v.1) (m • b - a)

section

variable (k : H) (A : I → Tokens) (j : H) (B C : I → Tokens)

def toll (x : Button M B) (a c : O.Fee) (i : I) :=
  (h i).c.fee (x i) ((q.panel k a).on A i) ((M.book i).mul (A i) (B i) (C i))
    ((q.panel (k+j) c).on C i)

/-- Toll (horizontal cost) with small tolerable deficit. -/
def Toll (a b : O.Fee) : Prop :=
  ∀ (w : ℝ), 0 < w → ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Battery M) (U : h.Cuts (cell B F)) (x : Button M B),
      (∀ᶠ i in s.U.f, Tenant (holders h i) (F i) (U i) (x i)) →
      (q.coin B).max δ (q.shortfall j B b F U) →
        (q.coin A).min (w * O.gross (q.z k A) - ε)
          (q.toll k A j B C x a (addC (a+b) w))

/-- Era-wise earning criterion with a width cushion. -/
def Flame (a : O.Fee) : Prop :=
  ∀ b, O.Live (q.z j B) b → Cushion O (q.z k A) (q.z j B) a b →
  ∀ (w : ℝ), 0 < w → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in q.u.f,
      (q.reg A t).Honors (q.reg B t) (q.reg C t) (q.shelves t) (q.mul A B C t)
        (q.fee k a t) (q.fee j b t) (q.fee (k+j) (addC (a+b) w) t)
        (δ * q.area t) ((w * O.gross (q.z k A) - ε) * q.area t)

/-- Via griddles with bounded apertures for context. -/
def Glazed (a : O.Fee) : Prop :=
  ∀ b, O.Live (q.z j B) b → Cushion O (q.z k A) (q.z j B) a b →
  ∀ (w : ℝ), 0 < w →
    ∃ (n : ℕ) (d : ℝ → ℝ) (Z : ℝ), Dimmer d ∧
      ∀ κ : ℝ, 0 < κ →
        ∀ᶠ t in q.u.f, ∃ z μ : ℝ, 0 ≤ z ∧ z ≤ Z ∧
          μ ≤ (O.gross (q.z j B) + κ) * q.area t ∧
          (q.reg A t).Griddle (q.reg B t) (q.reg C t) (q.shelves t) (q.mul A B C t) n d
            (q.fee k a t) (q.fee k (addC a w) t)
            (q.fee j b t) (q.fee j (addC b w) t)
            (q.fee (k+j) (addC (a+b) w) t) w z μ

end

/-- Strong against all relevant posts. -/
def Heats (j : H) (B : I → Tokens) : Prop :=
  ∀ k A C m,
    q.annual.Post k A m → q.annual.Post (k+j) C m → Annual.Later s A B C m →
      q.Matched k A j B C ∧ ∀ a, O.Live (q.z k A) a → q.Flame k A j B C a

/-- Handoff kit. All claims for calendars satisfying Setup. -/
structure Outcomes : Prop where
  valid : q.Reliable → q.annual.Valid
  full {j B b} {F : Battery M} {x : Button M B} :
    q.Bid j B → O.Valid b →
    (∀ᶠ i in s.U.f, Tenant (holders h i) (F i) ((q.panel j b).withWr B F i) (x i)) →
      q.Coupon j B b x
  raise {j B b x b'} :
    q.Bid j B → O.Valid b → q.Coupon j B b x → b ≤ b' → O.Valid b' →
      ∃ x', q.annual.Beats x x' ∧ q.Coupon j B b' x'
  get {j B b} : q.Bid j B → O.Valid b → ∃ x, q.Coupon j B b x
  flame {k A j B C a} :
    q.Charged k A → q.Charged j B →
    O.Live (q.z k A) a → q.Glazed k A j B C a →
      q.Flame k A j B C a
  toll {k A j B C a b} :
    q.Bid k A → q.Bid j B → q.Bid (k+j) C →
    Par (q.coin A) (q.coin C) → q.Matched k A j B C →
    q.Flame k A j B C a → O.Valid a → O.Live (q.z j B) b →
      q.Toll k A j B C a b
  earns {j B b x} :
    q.Reliable → q.Bid j B → q.Heats j B → O.Live (q.z j B) b →
    q.Coupon j B b x → q.annual.Earns x j b

end Calendar

class CouponKit : Prop where
  outcomes {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
    {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
    {S : Type*} {T J : Type} {q : Calendar s h O H S T J} :
    q.Setup → q.Outcomes

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
