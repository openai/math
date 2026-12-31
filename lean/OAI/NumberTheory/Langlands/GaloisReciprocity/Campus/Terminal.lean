module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.Climate
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Terminal compactness property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Campus
open Filter
open scoped Topology

variable {t : Terrain}

/-- Comparison of unary lattice terms along a limit. -/
structure Pass (P : ℕ → Palette) (Q : Palette) (l : Ultrafilter ℕ) where
  rel : ((n : ℕ) → (P n).Single) → Q.Single → Prop
  top : rel (fun _ => ⊤) ⊤
  bot : rel (fun _ => ⊥) ⊥
  sup {x y X Y} : rel x X → rel y Y → rel (fun n => x n ⊔ y n) (X ⊔ Y)
  inf {x y X Y} : rel x X → rel y Y → rel (fun n => x n ⊓ y n) (X ⊓ Y)
  tendsto {x X} : rel x X → Tendsto (fun n => rk (x n)) l (𝓝 (rk X))

/-- Compactness at terminal upgrade, for finitely many strong unary cuts with
asymptotically uniform approximation bounds. Captures one-position and fixed-prime
joint pitch diagrams, but says nothing for a varying prime. -/
def Terminal (W : Campus t) : Prop :=
  ∀ (l : Ultrafilter ℕ) (_ : (l : Filter ℕ) ≤ atTop)
    (D : ℕ → W.Kiosk) (Z : Type) [Finite Z] (x : (n : ℕ) → Z → (D n).S.Single),
    (∀ z ε, 0 < ε → ∃ c, ∀ᶠ n in l, (D n).Apx ε c ((D n).sf (x n z))) →
    ∃ (E : W.Kiosk) (y : Z → E.S.Single),
      ∀ p, ∃ P : Pass (fun n => (D n).wheel p) (E.wheel p) l,
        ∀ j z, P.rel (fun n => (D n).read p j (x n z)) (E.read p j (y z))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Campus
