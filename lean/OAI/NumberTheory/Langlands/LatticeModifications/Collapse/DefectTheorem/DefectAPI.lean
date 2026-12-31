module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Action
public import OAI.NumberTheory.Langlands.TriCat.AddOn
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# A defect estimate: charge comparison

An effective section and an approximate factorization with a narrow middle.
Estimate a measured charge using the charge on the middle.

Two variants: the image reading rule holds at a complementary kill and Y
is killed by the sum, or the rule holds everywhere.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory

class DefectTheorem : Prop where
  estimate {C D : TriCat} {E : Type} [AddCommMonoid E]
    {A : Action C E} {P : Price C} {p : Price D} {e : E} {F : C ⥤ D}
    {Q : C → ℂ} {r : D → ℂ} {Y : C} {K : ℝ}
    (send : P.Sends P (A.T e) 0.005)
    (exactF : TriCat.Exact F) (sendF : P.Sends p F 0.005)
    (charge : IsCharge r) (hk : 0 ≤ K) (bound : ∀ X, ‖r X‖ ≤ K * p.mass X)
    (vanish : ∀ X, A.liftId.Kill e X → Q X = 0)
    (rule : (∃ e' : E, P.Sends P (A.T e') 0.005 ∧ A.liftId.Kill (e + e') Y ∧
              C.AddOn (A.liftId.Supported (e + e')) Q ∧
              ∀ X, A.liftId.Kill e' X → Q X = r (F.obj X)) ∨
            (IsCharge Q ∧ ∀ X, Q X = r (F.obj X)))
    {G M R : D} (i : G ⟶ F.obj Y) (j : F.obj Y ⟶ M)
    (k : M ⟶ F.obj ((A.T e).obj Y)) (l : F.obj ((A.T e).obj Y) ⟶ R)
    (fac : j ≫ k = F.map (A.arrow e Y))
    {δ φ : ℝ}
    (costM : p.cost (i ≫ j) ≤ δ)
    (costR : p.cost (i ≫ j ≫ k ≫ l) ≤ δ)
    (low : p.mass (p.lower (φ - 0.10) G) ≤ δ)
    (high : p.mass (p.upper (φ + 0.10) G) ≤ δ) :
    ‖Q Y - r M‖ ≤ 10^12 * K * δ

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
