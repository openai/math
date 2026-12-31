module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Polynomial approximation as an induction principle. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset
open scoped Classical Topology

lemma stone {X ι : Type*} [TopologicalSpace X] (z : ι → X → ℝ)
    (zc : ∀ i, Continuous (z i))
    (sep : ∀ x y, (∀ i, z i x = z i y) → x = y)
    {K : Set X} (hK : IsCompact K)
    (P : (X → ℝ) → Prop)
    (mon : ∀ (n : ℕ) (l : Fin n → ι), P fun x => ∏ i, z (l i) x)
    (add : ∀ f g, Continuous f → Continuous g → P f → P g → P fun x => f x + g x)
    (scale : ∀ (a : ℝ) f, Continuous f → P f → P fun x => a * f x)
    {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Continuous g ∧ P g ∧ ∀ x ∈ K, |g x - f x| ≤ ε := by
  let u (i : ι) : C(X, ℝ) := ⟨_, zc i⟩
  have se : (Algebra.adjoin ℝ (Set.range u)).SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ : ∃ i, z i x ≠ z i y := not_forall.mp fun H => h (sep _ _ H)
    exact ⟨_, ⟨u i, Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, hi⟩
  obtain ⟨g, hg, h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      se ⟨_, hf⟩ hK hε
  refine ⟨g, g.continuous, ?_, fun x hx => (h x hx).le⟩
  clear h
  let Q (a : C(X, ℝ)) := ∀ (n : ℕ) (l : Fin n → ι),
    P fun x => a x * ∏ i, z (l i) x
  suffices ∀ b, Q b → Q (b * g) by
    have q : Q 1 := fun n l => by simpa using mon n l
    simpa using this _ q 0 Fin.elim0
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb n l
    simpa [Fin.prod_univ_succ, mul_assoc, u] using hb (n + 1) (Fin.cons i l)
  | algebraMap r =>
    intro b hb n l
    simp only [ContinuousMap.mul_apply]
    change P fun x => b x * r * _
    simp only [mul_comm _ r, mul_assoc]
    exact scale _ _ (by fun_prop) (hb n l)
  | add a a' _ _ h h' =>
    intro b hb
    rw [mul_add]
    intro n l
    simp only [ContinuousMap.add_apply, add_mul]
    exact add _ _ (by fun_prop) (by fun_prop) (h _ hb n l) (h' _ hb n l)
  | mul a a' _ _ h h' =>
    intro b hb
    rw [← mul_assoc]
    exact h' _ (h _ hb)

end OAI.NumberTheory.Langlands.Tensor.Support
