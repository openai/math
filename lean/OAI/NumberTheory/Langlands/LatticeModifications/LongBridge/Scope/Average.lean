module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Subadditive costs at a picking turret. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge



open Filter
open scoped Topology ENNReal

namespace Scope

variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A} (s : Scope μ Ω)

lemma sum_price_zero [∀ t, Fintype (s.R.M t)]
    (f : (t : s.R.T) → s.R.M t → ℝ≥0∞)
    (h : ∀ k : s.R.Pick, Tendsto
      (fun t => f t (k t) / ENNReal.ofReal (μ (s.mask k t))) s.R.U.f (𝓝 0)) :
    Tendsto (fun t => ∑ m, f t m) s.R.U.f (𝓝 0) := by
  let price (t) (m : s.R.M t) := f t m / ENNReal.ofReal (μ (s.cell m))
  choose k hk using fun t => Finite.exists_max (price t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun t => price t (k t) * ENNReal.ofReal (μ Ω))
    ?_ (fun _ => zero_le) ?_
  · simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (μ Ω)) (h k)
      (.inr ENNReal.ofReal_ne_top)
  · intro t
    beta_reduce
    rw [← s.sum_mass t, ENNReal.ofReal_sum_of_nonneg (fun _ _ => s.nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum (fun m _ => ?_)
    exact (ENNReal.div_le_iff ((ENNReal.ofReal_pos.mpr (s.cell_pos m)).ne')
      (ENNReal.ofReal_ne_top)).mp (hk t m)

private lemma piece_le (p : Finpartition Ω) {x} (d : Mask.Decides p x) (le : x ≤ Ω)
    (g : A → ℝ≥0∞) (bot : g ⊥ = 0)
    (join : ∀ a b, g (a ⊔ b) ≤ g a + g b) :
    g x ≤ ∑ a ∈ p.parts, g a := by
  classical
  have aux (S : Finset A) (h : S ⊆ p.parts) :
      g (S.sup id ⊓ x) ≤ ∑ a ∈ S, g a := by
    induction S using Finset.induction with
    | empty => simp [bot]
    | @insert a S ha ih =>
      rw [Finset.sup_insert, inf_sup_right, Finset.sum_insert ha]
      obtain ⟨am,hS⟩ := Finset.insert_subset_iff.mp h
      refine (join _ _).trans (add_le_add ?_ (ih hS))
      change g (a ⊓ x) ≤ g a
      rcases d a am with t|t
      · rw [inf_of_le_left t]
      · rw [t.eq_bot, bot]; exact zero_le
  simpa only [p.sup_parts, inf_of_le_right le] using aux p.parts (by rfl)

lemma piece_price_zero (f : s.R.T → A → ℝ≥0∞)
    (h : ∀ k : s.R.Pick, Tendsto
      (fun t => f t (s.mask k t) / ENNReal.ofReal (μ (s.mask k t))) s.R.U.f (𝓝 0))
    (sub : ∀ᶠ t in s.R.U.f, (∀ a, μ a = 0 → f t a = 0) ∧
      ∀ a b, f t (a ⊔ b) ≤ f t a + f t b)
    {x} (le : x ≤ Ω) :
    Tendsto (fun t => f t x) s.R.U.f (𝓝 0) := by
  let : ∀ t, Fintype (s.R.M t) := fun t => inferInstanceAs (Fintype (s.cells t))
  have k := s.sum_price_zero (fun t m => f t (s.cell m)) h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [sub, s.late_fine.eventually (Mask.eventually_decides Ω x)] with t h d
  have b := piece_le _ d le (f t) (h.1 _ s.mass.bot) h.2
  rw [← s.sum_cells t (f t) h.1, ← Finset.sum_attach] at b
  exact b

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
