module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Award
public import OAI.NumberTheory.Langlands.PayProof

/-!
# Normalized versus absolute rates

`Currencies` at a pose means the normalized rates (fees per meal length)
and absolute rates (fees per charge) agree at that pose, after correction
by the meal volume. We relate award with amount under the currency
condition.

No scaling claim *between* stations here: to transfer pay with targeted
absolute rates on both sides one would need to check both currency
conditions against a common normalized rate. Or, starting with an
absolute rate, one can normalize it and then receive an absolute rate
on the other side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


/-- Change denomination by pose-width multiplier. -/
def adjust (v : Qty → ℝ) (r : Wage.Rates Z) : Wage.Rates Z where
  recipe q z := v q * r.recipe q z
  cut q b := v q * r.cut q b
  earn q b z := v q * r.earn q b z

def normalized (X : Geo x) (r : Wage.Rates Z) : Wage.Rates Z :=
  adjust (fun q => (X.vol q)⁻¹) r

def absolute (X : Geo x) (ρ : Wage.Rates Z) : Wage.Rates Z :=
  adjust X.vol ρ

/-- Normalized rates ρ and absolute rates r. -/
structure Currencies (X : Geo x) (ρ r : Wage.Rates Z) (q : Qty) (b : ℚ) : Prop where
  bare (z : Z) : X.vol q * ρ.recipe q z = r.recipe q z
  cut : X.vol q * ρ.cut q b = r.cut q b
  earn (z : Z) : X.vol q * ρ.earn q b z = r.earn q b z

variable {q : Qty} {b : ℚ} {X : Geo x} {ρ r : Wage.Rates Z}


theorem currencies_normalized (wh : White x q) : Currencies X (normalized X r) r q b :=
  ⟨fun _ => mul_inv_cancel_left₀ (X.pos wh).ne' _,
   mul_inv_cancel_left₀ (X.pos wh).ne' _,
   fun _ => mul_inv_cancel_left₀ (X.pos wh).ne' _⟩

theorem currencies_absolute : Currencies X ρ (absolute X ρ) q b :=
  ⟨fun _ => rfl, rfl, fun _ => rfl⟩

variable [GeneralizedBooleanAlgebra Z] [x.U.CI]
variable {w : Wage x.U x.v.lamp Z}
variable (av : Availability x.U x.v.lamp)

open scoped Wage
include av

variable {a : Batch x.M.N} {μ : Z → ℝ}

/-- Bare value when revenue is given. -/
theorem tally_top (rev : Revenue (w.recipe.k q a) μ) (Ω : Z) :
    tally x w.recipe Ω q (fun _ => ⊤) (fun _ => ⊥) a = μ Ω := by
  have as := w.recipe.total_assembly av rev Ω
  rw [tally, difference_left, as.cost, as.spread_top]
  change (len _).sb (⊤ : Sb (w.recipe.total Ω q a).obj) = μ Ω
  rw [(len _).sb_top]
  exact as.attains

theorem tally_wage (rev : Revenue (w.recipe.k q a) μ) (b : ℚ) (Ω : Z) :
    tally x w.recipe Ω q (w.cut q b) (fun _ => ⊥) a = len _ (w.earns Ω q b a) := by
  have h : w.Full q a := ⟨μ, w.recipe.total_assembly av rev⟩
  exact h.difference_value Ω b


theorem Award.amount (cur : Currencies X ρ r q b)
    (h : Award x w.recipe q b (w.cut q b) ρ)
    {y d c} (s : Ship x q a y d c) (rev : Revenue (w.recipe.k q a) μ) :
    w.Amount r q b a c := by
  have e : μ = fun z => c * r.recipe q z := by
    funext z
    rw [← tally_top av rev, h.bare z s, X.worth.price s, mul_assoc, cur.bare]
  refine ⟨e ▸ rev, ?_, fun z => ?_⟩
  · refine (h.cut s).trans ?_
    rw [X.worth.price s, mul_assoc, cur.cut]
  · rw [← tally_wage av rev, h.earn z s, X.worth.price s, mul_assoc, cur.earn]

theorem award_of_amount (cur : Currencies X ρ r q b)
    (h : ∀ {a y d c}, Ship x q a y d c → w.Amount r q b a c) :
    Award x w.recipe q b (w.cut q b) ρ := by
  constructor
  · intro z a y d c s
    rw [tally_top av (h s).revenue, X.worth.price s, mul_assoc, cur.bare]
  · intro a y d c s
    rw [X.worth.price s, mul_assoc, cur.cut]
    exact (h s).cut
  · intro z a y d c s
    rw [tally_wage av (h s).revenue, (h s).earn, X.worth.price s, mul_assoc, cur.earn]


end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
