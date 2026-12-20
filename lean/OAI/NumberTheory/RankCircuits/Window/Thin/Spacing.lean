module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window


variable {ι : Type*}

def Spaced (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

structure Separated (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

lemma Spaced.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Spaced s x) (ht : t ⊆ s) : Spaced t x :=
  fun i hi j hj => hs i (ht hi) j (ht hj)

lemma Separated.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Separated s x) (ht : t ⊆ s) : Separated t x :=
  ⟨hs.spaced.subset ht, fun i hi j hj k hk => hs.avoid i (ht hi) j (ht hj) k (ht hk)⟩

end OAI.NumberTheory.RankCircuits.Window
