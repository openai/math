module

public import OAI.NumberTheory.Langlands.Price.PolyDef

/-!
# Vertical and horizontal monotonicity from Initial
-/

public section

namespace OAI.NumberTheory.Langlands.Price

structure InitialLaws {C : TriCat.{0}} (P : ℂ → Price C) (J : ℝ) : Prop where
  mass {z w : ℂ} : 0 < z.im → z.im ≤ w.im → z.re = w.re →
    ∀ X, (P z).mass X ≤ (P w).mass X
  low {z w : ℂ} : 0 < z.im → z.im = w.im → z.re ≤ w.re →
    ∀ {p X}, (P z).Low p X → (P w).Low p X
  high {z w : ℂ} : 0 < z.im → z.im = w.im → z.re ≤ w.re →
    ∀ {p X}, (P w).High p X → (P z).High p X
  disp {z w : ℂ} : 0 < z.im → 0 < w.im → (P z).Disp (P w) J
  close {z w : ℂ} {s : ℝ} : 0 < z.im → s ≤ 1/2 → ‖w-z‖ ≤ s*z.im →
    (P z).Close (P w) (2*J*s)

class InitialAPI : Prop where
  laws {C : TriCat.{0}} {P : ℂ → Price C} {D : ℕ} {J : ℝ} :
    IsPolyOn P uhp D → Initial P J → 0 ≤ J → InitialLaws P J

end OAI.NumberTheory.Langlands.Price
