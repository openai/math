module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Unbounded localization (P4 `pair:negligible`)

Use a large bounded-*phase* ultraproduct with no upper bound on mass.
We can descend charges that are bounded by a constant times mass.
Values use `Gauge.bar`, i.e., weighted hyperreals modulo infinitesimals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open DG CategoryTheory Limits Filter

variable {I : Type} (g : Gauge I)
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C)

@[instance_reducible]
def fog : BUP g.u C where
  Bulk X := ∃ a b, ∀ᶠ i in g.f, (P i).Ioc a b (X i)
  Neg X := g.bar (fun i => (P i).mass (X i)) = 0
  priced := False

abbrev world := (g.fog P).cat.triCat

abbrev Fam (C : I → DGCat.{0}) := ∀ i, (C i).Obj → ℝ

abbrev fee : Fam C := fun i => (P i).mass

/-- Value after localization. Specified when it descends. -/
def value (χ : Fam C) (Y : g.world P) : g.K :=
  Classical.epsilon fun x => ∀ X : (g.fog P).pre.Obj, ∀ _ : (g.fog P).ob X ≅ Y,
    x = g.bar (fun i => χ i (X.val i))

abbrev mass : g.world P → g.K := g.value P (fee P)


def Reads (χ : Fam C) : Prop :=
  ∀ (X : (g.fog P).pre.Obj) {Y : g.world P}, ∀ _ : (g.fog P).ob X ≅ Y,
    g.value P χ Y = g.bar (fun i => χ i (X.val i))

structure Bound (χ : Fam C) (M : ℝ) : Prop where
  charge (i) : IsCharge (C := (C i).triCat) (χ i)
  bound (i) (X) : |χ i X| ≤ M * (P i).mass X

def Range (a b : ℝ) (Y : g.world P) : Prop :=
  ∃ X : (g.fog P).pre.Obj, Nonempty ((g.fog P).ob X ≅ Y) ∧
    ∀ᶠ i in g.f, (P i).Ioc a b (X.val i)

structure Clear : Prop where
  valid : (g.fog P).Valid
  mass : g.Reads P (fee P)
  isZero (Y : g.world P) : IsZero Y ↔ g.mass P Y = 0
  reads {χ M} : Bound P χ M → g.Reads P χ
  charge {χ M} : Bound P χ M → IsCharge (g.value P χ)
  bound {χ M} : Bound P χ M → ∀ Y, |g.value P χ Y| ≤ g.u.std M * g.mass P Y

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
