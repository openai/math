module

public import OAI.NumberTheory.Langlands.FiberAverage
public import OAI.NumberTheory.Langlands.Extensions.Multiset.Mean
public import OAI.NumberTheory.Langlands.Extensions.Multiset.Paired
import OAI.NumberTheory.Langlands.Embedding
import OAI.NumberTheory.Langlands.Extensions.Multiset.Exterior

/-!
# Pairing polygons by the averaging argument

Auxiliary for P7 `rec:master`. For each p-adic valuation `P`, the measurements
`y P` are majorized by a fiber-average polygon, and averaging these measurements
at `P` and `P ∘ c` gives `x`.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Extensions

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {F K : Type} [Field F] [NumberField F] [NormedField K]

local notation "k" => QpBar p

private lemma bound_of_pairs (v : FinPlace F) (P : k →+* K) (hne : (v.labelFiber P).Nonempty)
    (c : k ≃+* k) (x : ℝ) (y : (k →+* K) → ℝ) (b : (F →+* k) → ℝ)
    (hy : ∀ Q, y Q + y (Q.comp c.symm.toRingHom) = x + x)
    (hb : ∀ Q, 𝔼 τ ∈ v.labelFiber Q, b τ ≤ y Q) :
    (𝔼 τ, b τ ≤ x) ∧ ((𝔼 τ, b τ) = x → (𝔼 τ ∈ v.labelFiber P, b τ) = y P) := by
  let f (τ) := b τ + b (c.toRingHom.comp τ)
  have hf (Q : k →+* K) : 𝔼 τ ∈ v.labelFiber Q, f τ ≤ x + x := by
    unfold f
    rw [← hy Q, Finset.expect_add_distrib, ← expect_labelFiber_comp]
    exact add_le_add (hb _) (hb _)
  have hcf : 𝔼 τ, b (c.toRingHom.comp τ) = 𝔼 τ, b τ :=
    Fintype.expect_equiv (embComp F c.toRingHom) _ _ fun _ ↦ rfl
  obtain ⟨hle, he⟩ := expect_le_of_fiber v P hne f _ hf
  unfold f at hle he
  rw [Finset.expect_add_distrib, hcf] at hle he
  refine ⟨by linarith only [hle], fun h ↦ ?_⟩
  specialize he (by rw [h])
  rw [Finset.expect_add_distrib, ← expect_labelFiber_comp, ← hy P] at he
  linarith only [he, hb P, hb (P.comp c.symm.toRingHom)]

open Multiset

lemma paired_of_fiber (v : FinPlace F) (P : k →+* K) (hne : (v.labelFiber P).Nonempty)
    (c : k ≃+* k)
    {α : Type*} (s : Multiset α)
    (x : α → ℝ) (y : (k →+* K) → α → ℝ)
    (hy : ∀ Q a, a ∈ s → y Q a + y (Q.comp c.symm.toRingHom) a = x a + x a)
    (n : ℕ) (b : (F →+* k) → Multiset ℝ) (hc : ∀ τ, (b τ).card = n)
    (hb : ∀ Q, (s.map (y Q)).MajorizedBy (orderMean n (v.labelFiber Q) b)) :
    s.Paired x (y P) (orderMean n Finset.univ b) (orderMean n (v.labelFiber P) b) := by
  let X := orderMean n Finset.univ b
  let Y (Q : k →+* K) := orderMean n (v.labelFiber Q) b
  have hcs : (s.map x).card = X.card := by simpa [X] using (hb P).card_eq
  have hp {t} (ht : t ≤ s) (Q) :
      (t.map (y Q)).sum + (t.map (y (Q.comp c.symm.toRingHom))).sum =
        (t.map x).sum + (t.map x).sum := by
    rw [← sum_map_add, ← sum_map_add]
    exact congrArg _ (map_congr rfl fun a ha ↦ hy Q a (mem_of_le ht ha))
  have hl {t} (ht : t ≤ s) :
      X.lowSum t.card ≤ (t.map x).sum ∧
        (X.lowSum t.card = (t.map x).sum →
          (Y P).lowSum t.card = (t.map (y P)).sum) := by
    unfold X Y
    rw [lowSum_orderMean (fun τ _ ↦ hc τ), lowSum_orderMean (fun τ _ ↦ hc τ)]
    refine bound_of_pairs v P hne c _ (fun Q ↦ (t.map (y Q)).sum) _ (hp ht) (fun Q ↦ ?_)
    rw [← lowSum_orderMean (fun τ _ ↦ hc τ)]
    apply ((hb Q).low _).trans
    simpa using lowSum_le_sum (map_le_map (f := y Q) ht)
  have low (i) (hi : i ≤ (s.map x).card) : X.lowSum i ≤ (s.map x).lowSum i := by
    obtain ⟨t, ht, he⟩ := exists_le_map_eq (firstN_le (s.map x) i)
    have : t.card = i := by rw [← card_map x t, he, card_firstN, min_eq_left hi]
    rw [lowSum, lowSum, ← he, ← this]
    exact (hl ht).1
  refine ⟨.of_low hcs ?_ low, hb P, fun ht he ↦ ((hl ht).2 he.symm).symm⟩
  apply le_antisymm
  · rw [sum_orderMean (fun τ _ ↦ hc τ), ← neg_le_neg_iff, ← Finset.expect_neg_distrib]
    refine (bound_of_pairs v P hne c _ (fun Q ↦ -(s.map (y Q)).sum) _ ?_ ?_).1
    · intro Q
      rw [← neg_add, hp le_rfl, neg_add]
    · intro Q
      rw [Finset.expect_neg_distrib, ← sum_orderMean (fun τ _ ↦ hc τ), (hb Q).sum_eq]
  · specialize low _ le_rfl
    rwa [lowSum_of_ge hcs.ge, lowSum_of_ge le_rfl] at low

end OAI.NumberTheory.Langlands.WeightMonodromy
