module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API
public import OAI.NumberTheory.Langlands.ED.Pencil

/-!
# The universal filtration criterion

If the cost has nonnegative sums over all universal tests, then we have a rank bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED

variable {C : Ac}

/-- Filtration with specified quotients from the top down. -/
inductive Filtration (T : Target C) : C → List C → Prop
  | nil {X} (h : aid X = 0) : Filtration T X []
  | cons {X Y Z l} {i : Mor Y X} {p : Mor X Z} (h : T.short i p)
      (tail : Filtration T Y l) : Filtration T X (Z :: l)

def copies (X : C) : ℕ → C
  | 0 => 0
  | n+1 => bip X (copies X n)

variable [Division] {d : Type} [Fintype d]

/-- A universal test. -/
def Universal (ws : List (Width d)) : Prop :=
  ∃ n : ℕ, ∀ {C : Ac.{0}} {T : Target C} {A : Diagram d C},
    T.Effective → IsPencil T Set.univ A →
    Filtration T (copies (A 0) n) (ws.map A)

class UniversalAPI : Prop where
  rank_le {ι : Type} [Fintype ι] {x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ}
      {G : Matrix ι ι ℂ} {β : ℝ} :
    Scores x y b G →
    (∀ ws, Universal ws → 0 ≤ bill (cost β x y b) ws) →
    G.rank * β ≤ 2

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
