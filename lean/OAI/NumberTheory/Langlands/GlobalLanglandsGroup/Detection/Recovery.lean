module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection.Boundary

/-!
# Recovery of centered segments from the boundary

Paper 6 pu:main. Suppose a geometric parameter comes with a multiset of blocks.
A priori, only some blocks are readable in terms of supercuspidal probes.
If the geometric and automorphic gamma divisors agree against those probes,
the raw cuspidal support must be the union of the centered strings of the readable
blocks. In application this exhausts all blocks by dimension count.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection

open BZ

universe u v

lemma decode_subset {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
    (P : A → Prop) (f : A → B) (hf : Set.InjOn f {a | P a})
    (s : Multiset B) :
    ∃ t : Multiset A, (∀ a ∈ t, P a) ∧ t.map f ≤ s ∧
      ∀ a, P a → t.count a = s.count (f a) := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | @cons b s ih =>
    obtain ⟨t, ht, hl, hc⟩ := ih
    by_cases h : ∃ a, P a ∧ f a = b
    · obtain ⟨a, ha, rfl⟩ := h
      refine ⟨a ::ₘ t, ?_, ?_, fun x hx ↦ ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl|h
        · exact ha
        · exact ht x h
      · rwa [Multiset.map_cons, Multiset.cons_le_cons_iff]
      · simp only [Multiset.count_cons, hc x hx,
          show f x = f a ↔ x = a from ⟨hf hx ha, congrArg f⟩]
    · refine ⟨t, ht, hl.trans (Multiset.le_cons_self _ _), fun x hx ↦ ?_⟩
      rw [Multiset.count_cons_of_ne (show f x ≠ b from fun e ↦ h ⟨_, hx, e⟩), hc x hx]

variable {K : Type} [NontriviallyNormedField K]

lemma base_rank_le {t : Multiset (Letter K)} {l} (hl : l ∈ t) :
    l.base.rank ≤ (t.map Letter.rank).sum :=
  Multiset.le_sum_of_mem (m := t.map Letter.rank) (Multiset.mem_map.mpr ⟨l, hl, rfl⟩)

lemma spread_base {t : Multiset (UPCusp K × ℕ)} {l}
    (hl : l ∈ spread t) : ∃ k, (l.base, k) ∈ t := by
  rw [spread, expand, Multiset.mem_bind] at hl
  obtain ⟨s, hs, hl'⟩ := hl
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨_, _, rfl⟩ := (string a.1 a.2).mem_letters.mp hl'
  exact ⟨a.2, ha⟩

variable {B : Type v}

/-- Predicted count of a geometric zero on a probe line. -/
def expected [DecidableEq B] (f : UPCusp K → ℕ → B) (s : Multiset B) (σ : UPCusp K) :
    ℝ → ℤ :=
  sample (fun k ↦ s.count (f σ k))

/-- If all boundary values through rank `n` agree, the cuspidal support consists of the
strings of a submultiset of geometric blocks. -/
theorem recover_segment [DecidableEq B] (n : ℕ)
    (f : UPCusp K → ℕ → B)
    (hf : ∀ (σ τ : UPCusp K) (h k : ℕ), σ.rank ≤ n → τ.rank ≤ n → f σ h = f τ k → σ = τ ∧ h = k)
    (s : Multiset B)
    (t : Multiset (Letter K)) (ht : (t.map Letter.rank).sum ≤ n)
    (e : ∀ σ : UPCusp K, σ.rank ≤ n →
      ∀ x, gap t σ x = expected f s σ x - expected f s σ (1 - x)) :
    ∃ m : Multiset (Seg K), expand m = t ∧
      (∀ a ∈ m, a.exp = 0 ∧ a.base.rank ≤ n) ∧
      m.map (fun a ↦ f a.base a.ht) ≤ s := by
  classical
  have hinj : Set.InjOn (Function.uncurry f) {a | a.1.rank ≤ n} := by
    intro a ha b hb hab
    obtain ⟨he, he'⟩ := hf _ _ _ _ ha hb hab
    exact Prod.ext he he'
  obtain ⟨u, hu, hul, huc⟩ := decode_subset (fun a : UPCusp K × ℕ ↦ a.1.rank ≤ n) _ hinj s
  have ex : spread u = t := by
    refine gap_ext (fun σ ↦ σ.rank ≤ n) ?_ (fun l hl ↦ (base_rank_le hl).trans ht) ?_
    · intro l hl
      obtain ⟨k, hk⟩ := spread_base hl
      exact hu _ hk
    · intro σ hσ x
      have : start u σ = expected f s σ := by
        rw [start_eq, expected]
        exact congrArg sample (funext fun k ↦ congrArg _ (huc (σ, k) hσ))
      rw [gap_spread, this, e _ hσ]
  refine ⟨_, ex, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨rfl, hu b hb⟩
  · rw [Multiset.map_map]
    exact hul

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection
