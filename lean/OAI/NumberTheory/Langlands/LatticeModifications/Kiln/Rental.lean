module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corner
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Renting corners for the actual-window tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open CategoryTheory.Langlands

open Supply Vacuum Dust
open scoped Ac

/-- Uniform parameters. -/
structure Dial where
  size : ℕ
  size_pos : 0 < size
  bound : ℝ → ℝ
  bound_pos : ∀ R, 0 < bound R
  tol : ℝ → ℝ → ℝ → ℝ
  count : ℝ → ℝ → ℝ → ℕ
  tol_pos : ∀ R ε δ, 0 < R → 0 < ε → 0 < δ → 0 < tol R ε δ
  degree : ℕ
  coefBound : ℝ

abbrev Curve := ℝ → ℝ

/-- Fee widths obey a uniform polynomial law. -/
def Dial.CurveLaw (D : Dial) (P : Curve) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ D.coefBound ∧ ∃ n ≤ D.degree, ∀ x > 0, P x = c*x^n

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

/-- There are (independent) lo/hi multipliers satisfying the corner tests. -/
def Moves (a : Rail G X) (b : Screen G Z) (k : ℕ) (f : Mor (X ⊗ₒ Y) Z) (e : ℝ) : Prop :=
  (∃ x : Spigot Y, G.rank x.carrier = 1 ∧ Low a b k (Palet.plug x.val f) e) ∧
  (∃ x : Spigot Y, G.rank x.carrier = 1 ∧ High a b k (Palet.plug x.val f) e)

variable (b : Book N Badge)

/-- Corners for the top-restricted differential price.
`a` is base width, `g` grain width, `u` rate unit,
`h` slab thickness, `δ` desired precision fraction. -/
def Ice (P : Curve) (c : Cell Badge) (a g u h δ : ℝ)
    (H : G.c.Cut (b.v c.A)) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ 0 < t ∧ s + t ≤ δ*h ∧
    ∃ r : Rail G (b.v c.A),
      t*u*(P a - δ) ≤ r.span ∧
      t*u*(P a - P (a - c.G.card*g) - δ) ≤
        (r.lastBand c.G.card).spanUnder H ∧
      ∀ j ∈ c.G, ∃ z : Screen G (b.v (c.A ∪ j)), z.Roll s t ∧
        Moves G r z c.G.card (b.mul c.A j (c.A ∪ j)) (δ*(t*u))

/-- Corners for the stacked differential price.
`y` is the extra grain; `c` is the whole cell including it. -/
def Coal (P : Curve) (c : Cell Badge) (y : Badges) (a g u δ : ℝ) : Prop :=
  let J := c.G.erase y
  let B := c.A ∪ y
  ∃ s t : ℝ, 0 ≤ s ∧ 0 < t ∧ s + t ≤ δ*G.W ∧
    ∃ (r : Rail G (b.v B)) (x : Spigot (b.v y)),
      t*u*(P (a+g) - P a - δ) ≤ r.span ∧
      t*u*(P (a+g) - P a - P (a+g - J.card*g) + P (a - J.card*g) - δ) ≤
        (r.lastBand J.card).span ∧
      G.rank x.carrier = 1 ∧ ∀ j ∈ J,
        ∃ (z : Screen G (b.v (B ∪ j))) (n : Band G (b.v (c.A ∪ j))),
          z.Roll s t ∧
          Moves G r z J.card (b.mul B j (B ∪ j)) (δ*(t*u)) ∧
          t*u*(P (a+g) - δ) ≤ n.span ∧
          Side n z (Palet.plug x.val (b.mul (c.A ∪ j) y (B ∪ j))) (δ*(t*u))

/-- Can test on a slab thickness dividing the width. -/
def Slabs (p : ℝ → Prop) : Prop :=
  ∃ m : ℕ, ∃ h : ℝ, 0 < h ∧ G.W = m*h ∧ p h

/-- Gate corners with slab insertion estimate.
`v` is the fast rate, `e` insertion error, `tol` filling tolerance.
Both in unit fractions. -/
def Frost (P : Curve) (c : Cell Badge) (A : Badges) (a g u h δ v e tol : ℝ) : Prop :=
  ∃ H : G.c.Cut (b.v c.A), G.Slim h H ∧ Ice G b P c a g u h δ H ∧
    ∀ (E : N), G.rank E = 1 → ∀ S : G.c.Cut (b.v c.A ⊗ₒ E), G.Slim h S →
      (G.c.size (⊤ : G.c.Cut (b.v c.A ⊗ₒ E)) - G.c.size (S ⊔ G.c.wr H E)
        ≤ h*u*tol) →
      G.SlimHall h (b.mul A c.A (A ∪ c.A)) S (e*v)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
