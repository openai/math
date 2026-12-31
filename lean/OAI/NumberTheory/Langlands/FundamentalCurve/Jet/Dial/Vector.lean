module

public import OAI.NumberTheory.Langlands.Profile.Edge

/-!
# Refining several flags independently
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open Filter Topology Function

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G] [IsTopologicalGroup G]
variable {ι : Type*} [Fintype ι]

lemma refine_vector (D : ι → Profile G → Prop) (split : ∀ i, Profile.Splits (D i))
    (R : (ι → Profile G) → (ι → Profile G) → Prop)
    (refl : ∀ f, (∀ i, D i (f i)) → R f f)
    (trans : ∀ f g k, (∀ i, D i (f i)) → (∀ i, D i (g i)) → (∀ i, D i (k i)) →
      f ≤ g → g ≤ k → R f g → R g k → R f k)
    (small : ∀ (_ : ι) (z : TimeGroup G), ∃ U ∈ 𝓝 1, ∃ c : ℝ, 0 < c ∧
      ∀ f g, (∀ i, D i (f i)) → (∀ i, D i (g i)) → f ≤ g →
        (∀ i, Profile.Thin (g i - f i) U c z) → R f g)
    {p q} (x : ∀ i, D i (p i)) (y : ∀ i, D i (q i)) (pq : p ≤ q) : R p q := by
  classical
  suffices ∀ (s : Finset ι) f, (∀ i, D i (f i)) → f ≤ q → (∀ i ∉ s, f i = q i) → R f q from
    this Finset.univ p x pq (by simp)

  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf le e
    rw [funext (fun i => e i (by simp))]
    exact refl q y
  | @insert i s _ ih =>
    intro f hf le e
    let g a j := if j = i then a else f j
    have diag : g (f i) = f := by funext j; by_cases h : j = i <;> simp [g, h]
    have d {a} (h : D i a) (j) : D j (g a j) := by
      unfold g; split
      · subst j; exact h
      exact hf j
    have m : Monotone g := by intro a b h j; unfold g; split <;> [exact h; exact le_rfl]
    have l : g (q i) ≤ q := by
      intro j; unfold g; split
      · subst j; exact le_rfl
      exact le j
    rw [← diag]
    refine trans _ _ _ (d (hf i)) (d (y i)) y (m (le i)) l ?_
      (ih _ (d (y i)) l ?_)
    · refine (split i).induction_edge (fun a b => R (g a) (g b))
        (fun _ _ _ va vb vc ab bc => trans _ _ _ (d va) (d vb) (d vc) (m ab) (m bc))
        ?_ (hf i) (y i) (le i)
      intro z
      obtain ⟨_,hu,_,hc,k⟩ := small i z
      filter_upwards [Profile.edge_valid _ z, Profile.edge_thin _ z hu hc] with t ht ht'
      refine k _ _ (d ht.1) (d ht.2.1) (m ht.2.2) fun j => ?_
      unfold g
      split
      · exact ht'
      rw [tsub_self]; exact Profile.thin_zero hc.le
    · intro j hj; unfold g; split
      · subst j; rfl
      · rename_i h; exact e j (by simpa only [Finset.mem_insert, h, false_or])

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
