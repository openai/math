module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year

/-!
# Glazing a chart

Synchrony feature of charting with ordered families of universal transverse
projections. Positive pages: the chosen section's image sits in a global flag.
Signed pages: likewise the kernel of the chosen row.

Splittings in the actor are helpful not just for reading the arithmetic
cuts off the actor's gear. Realizing a signed gear as a summand of a
global ambient wire also gives a global syntax for raw stores (before
passing to roofs). For this we need the splittings synchronized.
Flags are good because their ordering persists in steps: e.g., if we
see the positive kernel transported, we get a transported complement
and that complement must be comparable with the one on the other side,
so we have a match of projectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply Dust

variable {K : Ac.{0}} [Tensor K]

/-- Families of columns on `Y`, totally ordered by left factorization. -/
structure InChain (Y : K) where
  mem {X} (f : Mor X Y) : Prop
  comparable {X₁ X₂} {f : Mor X₁ Y} {g : Mor X₂ Y} :
    mem f → mem g → (∃ a, f = a ≫ₐ g) ∨ (∃ a, g = a ≫ₐ f)

/-- Families of rows on `Y`, totally ordered by right factorization. -/
structure OutChain (Y : K) where
  mem {X} (f : Mor Y X) : Prop
  comparable {X₁ X₂} {f : Mor Y X₁} {g : Mor Y X₂} :
    mem f → mem g → (∃ a, f = g ≫ₐ a) ∨ (∃ a, g = f ≫ₐ a)


structure Costumer.Glaze (E : Costumer K) where
  pages (T : Tray) (A) : InChain ((E.mill T).b.v A)
  columns (T : Tray) (c) : OutChain (((E.mill T).cell c).col)

namespace Costume

variable {E : Costumer K} {S : Script}

/-- Positive chart's up-range is in the global flag; column's down-kernel
on its projected part comes from the global flag. -/
structure Shiny (x : Costume E S) (g : E.Glaze) : Prop extends x.Ready where
  positive (a : S.Record) (A : Badges) : a.Sound → A ⊆ a.tray.badges →
    ∃ (X : K) (f : Mor X ((E.mill a.tray).b.v A)),
      (g.pages a.tray A).mem f ∧ ∀ v : x.View,
        ((x.eye v).eval.map ((x.chart a).base A).up).range =
          ((x.eye v).eval.map (x.wire.map f)).range
  negative (a : S.Record) (c : Cell Badge) : a.Sound → c.Fits a.tray.badges →
    ∃ (X : K) (f : Mor (((E.mill a.tray).cell c).col) X),
      (g.columns a.tray c).mem f ∧ ∀ v : x.View,
        let p := ((x.chart a).col c).proj
        ((x.eye v).eval.map (p ≫ₐ ((x.chart a).signed c).down)).ker =
          ((x.eye v).eval.map (p ≫ₐ x.wire.map f)).ker

end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
