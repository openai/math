module

public import OAI.NumberTheory.Langlands.Tensor.Law
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
public import Mathlib.Analysis.Convex.Basic

/-!
# Width on convex Euclidean patches

See Paper I Proposition `tensor:geometry`. Only a distance-preserving
parametrization of a convex subset is needed; the tariff is trivial or
nonarchimedean.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Classical in
/-- API assumption, with theorem `widthAPI` for closure. -/
class WidthAPI : Prop where
  width_eq_patch : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → τ.side = 0 →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E → X) {s : Set E}, Convex ℝ s →
      (∀ x ∈ s, ∀ y ∈ s, p.gap τ (f x) (f y) = dist x y) →
      ∀ (t : Finset E), (t : Set E) ⊆ s →
      p.width τ (t.image f) = meanWidth t

namespace Price.Law

alias width_eq_patch := WidthAPI.width_eq_patch

theorem width_eq [WidthAPI] {E K : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]
    {p : Price E K} {τ} (hp : p.Law τ) (hτ : τ.side = 0)
    (hd : ∀ x y, p.gap τ x y = dist x y) (t : Finset E) :
    p.width τ t = meanWidth t := by
  simpa only [Finset.image_id] using hp.width_eq_patch hτ id (convex_univ)
    (fun x _ y _ => hd x y) t (Set.subset_univ _)

end Price.Law
end OAI.NumberTheory.Langlands.Tensor
