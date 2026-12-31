module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

/-!
# Paired orders

A paired order also collects normal fees.

Given wage amounts y and planned pairing g as in Tiara, effective
exposures concern the wages from insertion. The normal comparison
also runs on every pairing, starter and helper, including when
discarding one lane. Thus, whereas an inserted (wage) unit of
pairing would ideally call for a unit of normal comparison and
consume one stock unit (per lane), a surcharge is necessary.
We allow any greater nonnegative surcharge amount h. It gives
exactly g+h in normal fees per unit price per dose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

open Pie Marks

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ι : Type}
    (T : Tiara a ι)

def surcharge (p : Nat.Primes) (b D : ℕ) : ℝ :=
  (2*b:ℝ) / ((p.val:ℝ)^D - 1)

structure Order (b : ℕ) extends T.marks.Command b where
  y : T.Socket → ℝ
  g : a.Buckle → ℝ
  h : a.Buckle → ℝ
  /-- Normal fee cap, at band end. -/
  limit : a.Buckle → ℝ

/-- Lower and upper bounds on net plain wages and pairing amounts,
and upper bound on surcharge amounts, in socket units. -/
structure Range (L : ℝ) (y : T.Socket → ℝ) (g h : a.Buckle → ℝ) : Prop where
  plain (k) : T.plain y g k ∈ Set.Icc L⁻¹ L
  pair (j) : T.pair g j ∈ Set.Icc L⁻¹ L
  extra (j) : T.pair h j ≤ L

variable {T} {b : ℕ}

namespace Order

structure Regular (o : T.Order b) (p : Nat.Primes) (D : ℕ) (L B : ℝ) : Prop
    extends o.toCommand.Regular B where
  range : T.Range L o.y o.g o.h
  pad (j) : surcharge p b D * o.g j ≤ o.h j
  limit (j) : o.limit j ∈ Set.Icc (0:ℝ) B

def use (o : T.Order b) : T.Socket → ℝ :=
  o.y + T.spent o.h

set_option backward.isDefEq.respectTransparency.types false in
def bill [Fintype ι] (o : T.Order b) (p : Nat.Primes)
    (f : T.marks.Ranking b) (i : T.marks.Invoice b) (cost : a.Buckle → ℝ) :=
  o.dose * (o.toCommand.fare f.score (T.hope p o.y o.g) 1 i +
    ∑ j, (o.g j + o.h j) * cost j)

end Order

variable (T) {y : T.Socket → ℝ} {g h : a.Buckle → ℝ} {L L' : ℝ}

lemma Range.mono (hr : T.Range L y g h) (hL : 0 < L) (hl : L ≤ L') :
    T.Range L' y g h :=
  let sub := Set.Icc_subset_Icc (inv_anti₀ hL hl) hl
  ⟨fun k => sub (hr.plain k), fun j => sub (hr.pair j), fun j => (hr.extra j).trans hl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
