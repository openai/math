module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Ink.Diameter

/-!
# Inverting an approximate substitution, with a bound independent of its degree

For `f` over a constant field, `0 < ‖t‖ < 1`, factor `g = f - t`. If `u` is a small parameter and
`‖g(u)‖ < ‖t‖^N`, then (since `‖g(0)‖ ≥ ‖t‖` and the leading coefficient has norm ≤ 1)
some root `z` has `‖u-z‖ < ‖z‖^N`. But `‖z‖ ≤ 1`, so `‖z‖ = ‖u‖` by ultrametricity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring

open Polynomial IntermediateField IsUltrametricDist

variable {k K : Type} [Field k] [NormedField K] [Algebra k K]
    [IsUltrametricDist K]

lemma norm_lock {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

omit [IsUltrametricDist K] in
private lemma ms (n : ℕ) (u : K) (s : Multiset K) (h : ∀ z ∈ s, ‖z‖ ^ n ≤ ‖u-z‖) :
    ‖(s.map (fun z ↦ 0-z)).prod‖ ^ n ≤ ‖(s.map (fun z ↦ u-z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow]
    refine mul_le_mul ?_ (ih ?_) (by positivity) (by positivity)
    · simpa using h a (by simp)
    · exact fun z hz ↦ h z (by simp [hz])

namespace Ink

variable (I : Ink k K)
include I

lemma residue_miss {t : K} (ht : ‖t‖ < 1) (a : k) :
    ‖t‖ ≤ ‖algebraMap k K a - t‖ ∧ ‖algebraMap k K a - t‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [h, ht.le]
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by rw [I.unit a h, norm_neg]; exact ht.ne'),
    I.unit a h, norm_neg, max_eq_left ht.le]
  exact ⟨ht.le,le_rfl⟩

lemma recoil [IsAlgClosed K] {u t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {n : ℕ} (hn : n ≠ 0) {f : k[X]} (h : ‖t - aeval u f‖ < ‖t‖ ^ n) :
    ∃ z : K, aeval z f = t ∧ ‖z‖ = ‖u‖ ∧ ‖u-z‖ < ‖u‖ ^ n := by
  let g := f.map (algebraMap k K) - C t
  have ev x : g.eval x = aeval x f - t := by simp [g]
  have c₀ : ‖t‖ ≤ ‖g.coeff 0‖ ∧ ‖g.coeff 0‖ ≤ 1 := by
    rw [coeff_sub, coeff_map, coeff_C_zero]
    exact I.residue_miss ht' _
  have ne : g ≠ 0 := by
    intro e
    rw [e,coeff_zero,norm_zero] at c₀
    exact ht.not_ge c₀.1
  have lc : ‖g.leadingCoeff‖ ≤ 1 := by
    suffices ∀ m, ‖g.coeff m‖ ≤ 1 from this _
    intro m
    by_cases hm : m = 0
    · exact hm ▸ c₀.2
    rw [coeff_sub, coeff_map, coeff_C, ite_eq_right hm, sub_zero]
    by_cases h' : f.coeff m = 0
    · simp [h']
    · exact (I.unit _ h').le
  obtain ⟨z,hz,d⟩ : ∃ z ∈ g.roots, ‖u-z‖ < ‖z‖ ^ n := by
    by_contra! h'
    refine h.not_ge ((pow_le_pow_left₀ (norm_nonneg _) c₀.1 n).trans ?_)
    rw [norm_sub_rev t, ← ev, coeff_zero_eq_eval_zero,
      (IsAlgClosed.splits g).eval_eq_prod_roots, (IsAlgClosed.splits g).eval_eq_prod_roots,
      norm_mul, norm_mul, mul_pow]
    exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) lc hn)
      (ms n u _ h') (by positivity) (norm_nonneg _)
  have e := (mem_roots ne).mp hz
  rw [IsRoot.def, ev, sub_eq_zero] at e
  have b : ‖z‖ ≤ 1 := by
    by_contra! b
    have f₀ : f ≠ 0 := by
      intro hf
      rw [hf, map_zero] at e
      simp [← e] at ht
    obtain ⟨m,hm,-⟩ := I.peak (pow_right_strictMono₀ b).injective f₀
    rw [e] at hm
    exact ht'.not_ge ((one_le_pow₀ b.le).trans hm.symm.le)
  have r := norm_lock (d.trans_le (pow_le_of_le_one (norm_nonneg _) b hn))
  exact ⟨z,e,r.symm,by rwa [r]⟩

end Ink

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring
