module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil

/-!
# Joint payouts — printing a family of wages

ZPay API for joint earnings. Asking about raw coupons `raw` (paid
sections), positive pricing at the physical level.
Print at width allowance h: Copy made of actual physical wage Pages
earning at pose prices (in years).

Claim: jointly pay by stacking Prints: actual joint earnings
at the pointwise maximum prices, issuing the intersection of raw
coupons (on all seen tokens).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open Emolument Supply Custodian Lander Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

/-- Arbitrary pose prices (on any badges). -/
abbrev Mask := ∀ A i, (v.a.T i).poses A → ℝ

def mask (r : v.Fee) : Mask v :=
  fun _ _ x => r (v.G.loc x)

/-- Wage Pages earning at specified pose prices.

No dependence on Legend. -/
def Print (h : ℝ) (u : Mask v) (d : v.Copy) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    let V := v.year i
    let B := d V A
    (Emolument.field V v.k v.a.T v.fuel A (u A)).Envelope B ∧
    B ≤ native v.k A ∧
    ∀ j, B j ≤ Depths.K h _

lemma print_mask_iff {v : Vigil x U y} {h : ℝ} {r : v.Fee} {d : v.Copy} :
    Print v h (mask v r) d ↔ v.Ready h r d := by
  constructor
  · intro e
    refine Eventually.mono e fun i e A ok => ?_
    obtain ⟨a,b,c⟩ := e A ok
    exact ⟨a,b,c⟩
  · intro e
    refine Eventually.mono e fun i e A ok => ?_
    obtain ⟨a,b,c⟩ := e A ok
    exact ⟨a,b,c⟩

/-- Delivery from an actual wage. -/
def Issued (h : ℝ) (d : v.Copy) : Prop :=
  ∀ᶠ i in U.f, ∀ᶠ j in (v.year i).f,
    v.Backed i j h ∧
    (∀ A, v.ok i A → v.Delivered j A (d (v.year i) A) h) ∧
    (∀ b, v.Seen j b → v.Paid i j b d)

section Family

variable {α : Type} [Fintype α]

/-- Stack positive wage Pages pointwise *before* issuing. -/
def stack (d : α → v.Copy) : v.Copy :=
  fun V A j => Finset.univ.sup (fun a => d a V A j)

/-- Maximum pose price; zero when the family is empty. -/
def maximum (u : α → Mask v) : Mask v :=
  fun A i x => ⨆ a, u a A i x

/-- Issues the intersection of raw coupons through the actual Era. -/
def Crossed (d : α → v.Copy) : Prop :=
  ∀ᶠ i in U.f, ∀ b, v.Seen i b →
    (v.raw (stack v d)).cut i b =
      Finset.univ.inf (fun a => (v.raw (d a)).cut i b)

end Family

/-- Delivery law from positive wages and their joint payouts. -/
structure Printer : Prop where
  mono {h H u d} : Print v h u d → h ≤ H → Print v H u d
  issued {h u d} : Print v h u d → 0 ≤ h → Issued v h d
  stack {α : Type} [Fintype α] (h : ℝ) (u : α → Mask v) (d : α → v.Copy)
    (pos : 0 ≤ h) (print : ∀ a, Print v h (u a) (d a)) :
    Print v h (maximum v u) (stack v d) ∧ Crossed v d

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
