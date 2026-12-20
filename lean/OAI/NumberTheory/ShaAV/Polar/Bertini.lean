module

public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Real.Basic

/-!
# Local freedom to impose transversality

An affine family of sections whose translation space is basepoint-free.
Choose independently `g` members by parameters ranging over a residue grid.
If it is sufficiently large (polynomial in the degree), one can force
transversality robust to arbitrary changes *within* the selected residue
classes. No good reduction condition on the variety or sections.
-/

namespace SAV

/-- Quantitative Bertini input. -/
public class BertiniTheory : Prop where
  bertini (X : AV) :
    ∃ C : ℕ, ∀ {d : ℕ} {T : Type} [Fintype T]
      (f : Fin X.g → X → ℂ) (u : T → X → ℂ),
      (∀ j, f j ∈ X.forms d) →
      (∀ i, u i ∈ X.forms d) →
      (∀ x, ∃ i, u i x ≠ 0) →
      ∀ (v : AbsoluteValue ℂ ℝ), (∀ a b, v (a + b) ≤ max (v a) (v b)) →
      ∀ (s : Finset ℂ), (∀ a ∈ s, v a ≤ 1) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b)) →
      (d + 2) ^ C < s.card →
        ∃ a : Fin X.g → T → ℂ, (∀ j i, a j i ∈ s) ∧
          ∀ b : Fin X.g → T → ℂ, (∀ j i, v (b j i - a j i) < 1) →
            X.Transverse d (fun j => f j + ∑ i, b j i • u i)

end SAV
