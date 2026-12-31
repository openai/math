module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.TileDefs
public import OAI.NumberTheory.Langlands.LabScale.Make
public import OAI.NumberTheory.Langlands.LabelKit.HasReps.FullPlan
public import OAI.NumberTheory.Langlands.ScaleReplica
public import Mathlib.Data.Finsupp.Order

/-!
# Row plan and tile reads
-/

@[expose] public section

noncomputable section

/-!
## Thick rows of labels

We use one fixed row category for thick interpolation. Its atomic rows include all
integral digit ports, and also a skeleton to allow arbitrary labels up to additive
isomorphism.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

variable {K : GField} (b : Port K)

/-- The replica, with components `b.seq j`. -/
@[implicit_reducible] def Port.rep : Replica family :=
  scale.make b.cell b.regular

/-- Label (the ultraproduct of the cells). -/
@[implicit_reducible] def Port.label : ALab kit := b.rep.obj

/-- The full plan. -/
@[implicit_reducible] def plan : ALab.Plan kit where
  Base := (Σ K : GField, Port K) ⊕ scale.hasReps.skeleton.Base
  atomLabel := Sum.elim (fun kb => kb.2.label) scale.hasReps.skeleton.lab
  N := scale.nulls

lemma full_plan : plan.Full := by
  intro A
  obtain ⟨i, e, he⟩ := scale.hasReps.skeleton.cover A
  exact ⟨plan.atom (.inr i), e, he⟩

/-- Distinguished row for each port. -/
@[implicit_reducible] def Port.row : plan.rows :=
  plan.atom (.inl ⟨K, b⟩)

namespace Port

lemma label_row : plan.label b.row = b.label := rfl

lemma rep_seq (j : ℕ) : b.rep.seq j = b.seq j := rfl

lemma label_seq (j : ℕ) : b.label.lab.seq j = (b.seq j).lab := rfl

lemma rate_eq_width : scale.rate b.label.lab = K.d * b.width :=
  (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr K.d_pos.ne')).symm

lemma width_nonneg : 0 ≤ b.width :=
  div_nonneg (scale.rate_nonneg b.label.lab) (Nat.cast_nonneg _)

end Port

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick

/-!
## Tile reads

Digit reads by residue after taking the centered literal.
Projection along removed digits by scalar multiplication.
For a short API we totalize `approx` here; the additive-defect condition is
proved later.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open scoped Ac
open NumberField

/-- Digit widths by rational prime, used with nonnegative entries. -/
abbrev Digits := Nat.Primes →₀ ℝ

/-- Total digit width. -/
def Digits.total (δ : Digits) : ℝ := δ.sum (fun _ x => x)

/-- Modulus for digit cuts. -/
def Digits.factor (δ : Digits) (j : ℕ) : ℕ :=
  ∏ q ∈ δ.support, (tileModulus q (δ q) j : ℕ)

open Classical in
/-- Turn a family into an approximate map if it has tiny defect. -/
def Port.approx {K L : GField} (b : Port K) (c : Port L)
    (f : (j : ℕ) → b.cell j → c.cell j) :
    ALab.Approx plan.N b.label c.label :=
  if h : scale.TinyDefect f then b.rep.approx c.rep f h else 0

variable (K : GField) (p : Nat.Primes) (D : ℝ)

/-- Read a residue after multiplying the literal by a scalar. -/
def castRead (b : Port K) (z : ℕ → 𝓞 K) :
    ALab.Approx plan.N (tile K p D).label b.label :=
  (tile K p D).approx b (fun j x => b.red j (z j * literal K p D j x))

/-- The associated row arrow. -/
def castDual (b : Port K) (z : ℕ → 𝓞 K) :
    Mor b.row (tile K p D).row :=
  plan.dual (tile K p D).row b.row (castRead K p D b z)

/-- Dual of the residue on the literal. -/
def residue (b : Port K) : Mor b.row (tile K p D).row :=
  castDual K p D b (fun _ => 1)

/-- Restriction (projection) from width D to D', after cutting the given digits.
Use with `D' + δ.total ≤ D`, nonnegative widths. -/
def project (D' : ℝ) (δ : Digits) : Mor (tile K p D).row (tile K p D').row :=
  castDual K p D' (tile K p D) (fun j => δ.factor j)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
