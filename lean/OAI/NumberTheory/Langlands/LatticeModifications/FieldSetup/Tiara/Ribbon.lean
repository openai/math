module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Rigal

/-!
# Metering with paired sockets

Tiara.TransferAPI, like the unary version without portions
or tinted banks; bids at multiplier one. Additionally, on
each buckle, a normal comparison (Duet) is required for each
order in a wage reading. This specifies a price up to a cap
(at the band end). It requires interaction of both lanes
through the output precision (same guard as for receipt
arcs); on input additionally through the cap.

To control the archimedean coordinates in comparisons, we
ask that across sites the plates for these two lanes cohere
as follows. Having fixed in advance a compact offset set,
after designing the rig and given the scale unit, choose one
offset for the plan. At each site we require matching degrees
and base representatives related by this offset.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

open Marks Engine Rates Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {b : ℕ}
    {a : S.QuakeShape} {ι : Type}
    {T : Tiara a ι}

abbrev Plates (T : Tiara a ι) (l : S.Scope p) := T.base.Plates l

structure Order.Sees (o : T.Order b) (D : ℕ) (K u : ℝ)
    (X : T.Plates l) (i : T.marks.Invoice b) (cost : a.Buckle → ℝ) : Prop where
  small : i.Small K o.tax
  usual (d) : T.marks.Receives D (first a) (X d)
    (u * (K * o.tax)) i.song (i.cost u)
  duet (j) : Duet D (X (T.dock false)) (X (T.dock true)) T.hub j
    (u * (K * o.tax)) (u * (o.limit j + K * o.tax)) (u * cost j)
    i.song (i.cost u)
  nonneg (j) : 0 ≤ cost j
  cap (j) : exp (T.split j).band.stop * cost j ≤ o.limit j

structure Ratio (X : T.Plates l) (g : Offset S.n F) : Prop where
  offset : (X (T.dock true)).h = (X (T.dock false)).h * Offset.adel g
  degree : (X (T.dock true)).degree = (X (T.dock false)).degree

variable {m : Micro} {w : Stock m} {J : Type} [Fintype J]

structure Request (p : Nat.Primes) (D : ℕ) (v : PieSeason) (L : ℝ)
    (tag : w.Leaf → ι) (o : J → T.Order b) : Prop where
  few : Fintype.card w.Leaf ≤ m.lg ^ 10
  regular (j) : (o j).Regular p D L v.B
  sum : ∑ j, (o j).dose ≤ v.B
  capacity (k) :
    (1+v.B⁻¹) * ∑ j, (o j).dose * (o j).use k ≤ capacity S.clock tag k.1

variable [Fintype ι]

def Read (D : ℕ) (K : ℝ) (o : J → T.Order b)
    (f : T.marks.Ranking b)
    (u : ℝ) (X : T.Plates l) (exact : Bool) (z : ℝ) : Prop :=
  ∃ (i : J → T.marks.Invoice b) (cost : J → a.Buckle → ℝ),
    (exact = true → ∀ j, (i j).song = (o j).aim) ∧
    (∀ j, (o j).Sees D K u X (i j) (cost j)) ∧
    z = ∑ j, (o j).bill p f (i j) (cost j)

structure Lease (l : S.Scope p) (D : ℕ) (K : ℝ) (F₀ : S.Metar) (H : Set (Offset S.n F))
    (v : PieSeason) (tag : w.Leaf → ι) (o : J → T.Order b)
    (f : T.marks.Ranking b)
    (r : Rig S.clock w Empty) : Prop where
  layout : v.Layout r
  plan (u) (hu : u ∈ Set.Ioc 0 v.u0) (g) (hg : g ∈ H) :
    ∃ (P : r.R.Plan r.g) (W : r.R.Swatches S.chassis), P.Fits r.level v.s u ∧
      ∀ (X : T.Plates l), Garland.Mild X F₀ v.s u → Ratio X g →
      ∀ y, Garland.Lit X v u tag r y →
        v.Helps u r P W y (Read D K o f u X)


def Issues (T : Tiara a ι)
    (l : S.Scope p) (f : T.marks.Ranking b)
    (D : ℕ) (L K : ℝ) (F₀ : S.Metar) (H : Set (Offset S.n F))
    (v : PieSeason) (m : Micro) : Prop :=
  ∀ {w : Stock m} (tag : w.Leaf → ι)
    {J : Type} [Fintype J] (o : J → T.Order b),
    Request p D v L tag o → ∃ r, Lease l D K F₀ H v tag o f r

class TransferAPI : Prop where
  yearly :
    ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} {b D}, l.MeterSize b D →
    ∀ {a : S.QuakeShape} {ι : Type} [Fintype ι] {T : Tiara a ι}, T.Good p →
    ∃ f : T.marks.Ranking b, ∀ L ≥ 1, ∃ K ≥ 1,
      ∀ F₀ H, IsCompact H → YearlyPies (T.Issues l f D L K F₀ H)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
