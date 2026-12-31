module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Griddle
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Bows

/-!
# Gifts warm the payer

A `Tip` is a powered lower bound on the product price for
all selections of raw cuts. Taking a tenant's near-optimal Hall witness,
obtain the `Honors` inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic

universe u

/-- Gift to lower bound on earnings. -/
class ServiceKit : Prop where
  honors {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g}
    {S : Type u} {X Y Z : Wire g} {p : Register U g S X}
    {q : Register U g S Y} {r : Register U g S Z}
    {x f a a' b c t e} :
    (∀ᶠ i in U.f, Stock (L i)) →
    p.Fiscal x → Par p.money r.money →
    p.crate.Room a → p.crate.Room a' → 0 ≤ e →
    p.Tip q r f a a' b c t e →
      p.Honors q r L f a b c t (p.gain a a' - e)

namespace Register

variable {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g}
  {X Y Z : Wire g} {S : Type u}
  {p : Register U g S X} {q : Register U g S Y} {r : Register U g S Z}
  {f : Pair X Y Z} {n : ℕ} {d : ℝ → ℝ} {a a' b b' c : S → ℝ} {x w C μ : ℝ}

lemma Bows.griddle [ServiceKit.{u}]
    (h : p.Bows q r f n a a' b b' c w C μ d)
    (stock : ∀ᶠ i in U.f, Stock (L i))
    (fiscal : p.Fiscal x)
    (par : Par p.money r.money)
    (ha : p.crate.Room a) (ha' : p.crate.Room a')
    (hw : 0 ≤ w) (hc : 0 ≤ C) :
    p.Griddle q r L f n d a a' b b' c w C μ := by
  intro e u he hu hm hgain
  refine ServiceKit.honors stock fiscal par ha ha' ?_ (h e u he hu hm hgain)
  exact mul_nonneg (mul_nonneg (mul_nonneg he.le hw) hu.le) (pow_nonneg hc _)


end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
