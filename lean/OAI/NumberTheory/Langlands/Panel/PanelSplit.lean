module

public import OAI.NumberTheory.Langlands.Panel.PanelBook
public import OAI.NumberTheory.Langlands.LayoutSplit

/-! Approximating page values by finitely many scalar layers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac

variable {Ω ι : Type} [Fintype ι] {C D : Ac.{0}}
variable [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]

/-- Finite scalar splitting, natural on J and compatible with all page cuts. -/
structure Bands (P : Panel Ω C D) (p : Page Ω ι) (x : ι → ℝ)
    {n : ℕ} (c : Fin (n+1) → ℝ) (ε : ℝ) where
  split (X : C) : Split (P.J X) (Fin (n+1))
  v (X : C) : Score2 (Sb (P.J X))
  natural {X Y} (f : Mor X Y) (s) :
    P.J.map f ≫ₐ (split Y).proj s = (split X).proj s ≫ₐ P.J.map f
  stable (X : C) (y) (t) : (split X).Stable (P.slice X (p.point y) t)
  threshold (X : C) (j : Fin n) :
    (split X).part (Set.Iic j.castSucc) = P.slice X (p.point x) (c j.castSucc)
  ge_v (X : C) (t) : (v X).ge t = (split X).part {i | t ≤ c i}
  approx (X : C) :
    dist (P.book X (p.point x)) (v X) ≤ Real.sqrt (len C X) * ε

/-- Finite approximation and clipping estimates. -/
class SplitAPI : Prop where
  bands (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ), StrictAnti c ∧
      ∀ {Ω ι : Type} [Fintype ι] {C D : Ac.{0}}
        [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
        (P : Panel Ω C D) (p : Page Ω ι) (x : ι → ℝ), P.rate * p.dot x x ≤ B →
        Nonempty (Bands P p x c ε)
  clip {Ω ι : Type} [Fintype ι] {C D : Ac.{0}}
      [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
      (P : Panel Ω C D) (X : C) (p : Page Ω ι) (x : ι → ℝ)
      {B K : ℝ} (hB : 0 ≤ B) (h : P.rate * p.dot x x ≤ B) (hK : 0 < K) :
    let f := P.book X (p.point x)
    dist f ((f ⊔ Score2.constant (-K)) ⊓ Score2.constant K) ≤
      Real.sqrt (len C X) * (2*B/K)

end OAI.NumberTheory.Langlands.Panel
