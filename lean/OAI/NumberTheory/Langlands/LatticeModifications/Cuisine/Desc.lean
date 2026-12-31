module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage

/-!
# Paid wage valuation

Lower API serving KH-gallery and capsule issuance. At a live pose, a wage
pays a raw cut (whole or EP subobject). The bare recipe gives an
assembly on each mask Ω. Our values here are its subassembly generated
by that cut. The paid `cash` displays the assembly; `Amount` postulates the
pointwise revenue and two length formulas.

This file only handles valuation on individual swells and squares of
their assemblies. Continuity of rates, uniform generation and widths/stamp
eligibility are handled separately.
-/

@[expose] public noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
  {p : Lamps M} {Z : Type}

namespace Wage


structure Rates (Z : Type) where
  cut : Qty → ℚ → ℝ
  earn : Qty → ℚ → Z → ℝ
  recipe : Qty → Z → ℝ

def Rates.net (r : Rates Z) (x : Qty) (b : ℚ) (z : Z) : ℝ :=
  r.cut x b - r.earn x b z

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.rates (vol : Qty → ℝ) (fee : Qty → Z → ℝ) :
    Rates Z :=
  ⟨fun x _ => vol x, fun x _ => fee x, fee⟩

section
variable {U : UFrame I} (w : Wage U p Z) (x : Qty) (b : ℚ)
  (a : Batch M.N)

def cropped : Pocket (meal U p a) :=
  Pocket.take w.credit.isSome (w.cut x b a)

def slit (z : Z) : Sb (meal U p a) :=
  w.cut x b a ⊓ w.recipe.k x a z

def kernel (z : Z) : Sb (w.cropped x b a).obj :=
  (w.cropped x b a).insert.pull (w.recipe.k x a z)

end

variable [GeneralizedBooleanAlgebra Z]

variable {U : UFrame I} (w : Wage U p Z) (Ω : Z) (x : Qty) (b : ℚ)
  (a : Batch M.N)

/-- The arrow of the paid assembly. Requested on poses. -/
def cash (z : Z) : Mor (w.cropped x b a).obj (w.earns Ω x b a) :=
  Pocket.takeMap w.credit.isSome _ _ (w.recipe.total Ω x a |>.β z)

def forward (x' : Qty) (b' : ℚ) {a a'} (f : Tape M a a') :
    Mor (w.cropped x b a).obj (w.cropped x' b' a').obj :=
  Pocket.takeMap w.credit.isSome _ _ (mealMap U p f)

structure Amount (w : Wage U p Z) (r : Rates Z) (x : Qty) (b : ℚ) (a : Batch M.N)
    (c : ℝ) : Prop where
  revenue : Revenue (w.recipe.k x a) (fun z => c * r.recipe x z)
  cut : (len _).sb (w.cut x b a) = c * r.cut x b
  earn (Ω : Z) : len _ (w.earns Ω x b a) = c * r.earn x b Ω

/-- Rate package with sends at **fixed fee** between poses. -/
structure Pays (s : Station I) (w : Wage s.U p Z) (r : Rates Z) : Prop where
  amount {x b a y m c} : w.pose x b → Swell M s x a y m c →
    w.Amount r x b a c
  sends {b x a y m c x' a' y' m' c'} :
    w.pose x b → Swell M s x a y m c →
    w.pose x' b → Swell M s x' a' y' m' c' →
    x ≤ x' → (∀ᶠ i in s.U.f, y i ≤ y' i) →
    ∀ f : Tape M a a', w.Paid x b x' b f

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
