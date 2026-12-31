module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel

/-!
# Diamond transactions

We will use the following *raw* diamond inequality certificate.
Consider two coupons shifted by fees t,s on top of fees a,b, and
a product coupon at fee c admitting all cartesian requests with
c ≥ a+b. Take a common window W=(t+s)*width, where s,t are
complementary cushioning shifts with a≤s,b≤t. Combine the two
coupons by the diamond. Atoms land in product atoms, since the
shifts sum to a full window. And, after intersecting each input
order with the reduction of its reserve K/L, the input profiles
are ≤ reserve ranks R,S. Thus the cost of the product order
is at least the length of that diamond, i.e. at least

`S*inputLength₁ + R*inputLength₂ - W*R*S`

by integrating the product of profile deficiencies.

Here we state the exact raw certificate needed; its realization from
diamond theory on one side, and application to the limiting economics on
the other, are separate.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
open Filter
open scoped Ac Topology

variable {U : UFrame I}



namespace Satchel

open CategoryTheory.Langlands

/-- Yearwise financial compatibility for cartesian requests. -/
structure Cart (U : UFrame I) (X : Satchel C) (Y : Satchel C) (Z : Satchel C) : Prop where
  width : ∀ᶠ i in U.f, X.s.width i = Z.s.width i ∧ Y.s.width i = Z.s.width i
  unit : ∀ᶠ i in U.f, Z.c.unit i = X.c.unit i * Y.c.unit i
  mass : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ i in U.f, Z.c.mass i ≤ M * (X.c.mass i * Y.c.mass i)

variable {X : Satchel C} {Y : Satchel C} {Z : Satchel C}

def Trades
    (W : I → ℝ) (f : X.S → ℝ) (g : Y.S → ℝ) (c : Z.S → ℝ)
    (l : X.CashList) (k : Y.CashList) (i : I) (p : Finset (Z.sites i)) : Prop :=
  ∀ (K : Sb (gen _ (X.c.bundle i))) (L : Sb (gen _ (Y.c.bundle i))),
    rk L * rk (X.order W f l i ⊓ genRed (W i) K) +
      rk K * rk (Y.order W g k i ⊓ genRed (W i) L) - W i * rk K * rk L ≤
      rk (p.sup (Z.posn i (W i) c))

def Opens (U : UFrame I) (X : Satchel C) (Y : Satchel C) (Z : Satchel C)
    (W : I → ℝ) (f : X.S → ℝ) (g : Y.S → ℝ) (c : Z.S → ℝ) : Prop :=
  ∀ n m, ∃ q, ∀ᶠ i in U.f,
    ∀ (l : X.CashList) (k : Y.CashList),
    (∀ x ∈ l i, x ∈ X.s.tier i n) → (∀ y ∈ k i, y ∈ Y.s.tier i m) →
    ∃ p : Finset (Z.sites i), (∀ z ∈ p, z ∈ Z.s.tier i q) ∧
      p.card ≤ (l i).card * (k i).card ∧ Trades (Z := Z) W f g c l k i p

end Satchel
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
