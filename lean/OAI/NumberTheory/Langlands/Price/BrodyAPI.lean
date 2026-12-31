module

public import OAI.NumberTheory.Langlands.Price.PolyDef

/-!
# The polynomial disk theorem (P4 windows:brody)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open Metric

structure BrodyBound (D : ℕ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  coeff {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} :
    PolyOn P (ball 0 1) F D →
    ∀ X k, ‖(F X).coeff k‖ ≤ B * (P 0).mass X
  disk {C : TriCat.{0}} {P : ℂ → Price C} {z : ℂ} {r : ℝ} :
    0 < r → IsPolyOn P (ball z r) D →
    ∀ {w}, ‖w - z‖ ≤ r/2 → (P z).Close (P w) (B * ‖w - z‖ / r)
  halfPlane {C : TriCat.{0}} {P : ℂ → Price C} :
    IsPolyOn P uhp D →
    ∀ {z w : ℂ}, 0 < z.im → 0 < w.im →
      (P z).Close (P w) (B * ‖w - z‖ / min z.im w.im)

noncomputable def brody (D : ℕ) : ℝ :=
  open Classical in
  if h : ∃ B, BrodyBound D B then h.choose else 1

class Brody : Prop where
  bound (D) : BrodyBound D (brody D)

end OAI.NumberTheory.Langlands.Price
