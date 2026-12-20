module

public import OAI.NumberTheory.ShaFiniteness.Green.Asum
import OAI.NumberTheory.ShaAV.Seed.Ram.Enlarge
import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Quantitative avoidance

Given finitely many nonzero linear forms and a place, we will want **one** small
argument at which every form is large relative to (at least) a chosen coefficient.
The loss is bounded by twice the number of forms (plus two), and only occurs at
the archimedean places.
-/

public section

namespace SAV.Volume

open Finset Real OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

/-- Elementary union bound. Each of a menu of bad events has a witness
coordinate: conditional on all other coordinates, the event fixes that
coordinate uniquely (if at all). -/
private lemma avoid_event {ι Z B : Type*} [Fintype ι] [Fintype Z] [Fintype B]
    (h : Fintype.card Z < Fintype.card B) (i : Z → ι)
    (bad : Z → (ι → B) → Prop)
    (unique : ∀ z f g, bad z f → bad z g → (∀ j, j ≠ i z → f j = g j) → f = g) :
    ∃ f, ∀ z, ¬ bad z f := by
  classical
  by_contra! hbad
  choose z hz using hbad
  let φ : B × (ι → B) → Z × (ι → B) :=
    fun (b, f) => (z f, Function.update f (i (z f)) b)
  have inj : Function.Injective φ := by
    rintro ⟨b, f⟩ ⟨c, g⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨he, hu⟩ := heq
    rw [← he] at hu
    refine Prod.ext ?_ (unique _ _ _ (hz f) (he.symm ▸ hz g) (fun j hj => ?_))
    · simpa only [Function.update_self] using congrFun hu (i (z f))
    · simpa only [Function.update_of_ne hj] using congrFun hu j
  haveI : Nonempty B := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt h)
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  exact (mul_lt_mul_of_pos_right h (Fintype.card_pos (α := ι → B))).not_ge hc

private lemma archSample (g : ℂ ≃+* ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ t : Fin n → ℂ, (∀ i, t i ∈ alg ∧ (World.inf g).v (t i) ≤ 1) ∧
      ∀ i j, i ≠ j → 1 ≤ n * (World.inf g).v (t i - t j) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun i => (i.val : ℂ) / n, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact alg.div_mem (natCast_mem _ _) (natCast_mem _ _)
  · rw [map_div₀, World.inf_nat, World.inf_nat]
    exact (div_le_one hn').mpr (by exact_mod_cast i.isLt.le)
  intro i j hne
  rw [← sub_div, ← Int.cast_natCast (R := ℂ) i.val, ← Int.cast_natCast (R := ℂ) j.val,
    ← Int.cast_sub, map_div₀, World.inf_nat, mul_div_cancel₀ _ hn'.ne', World.inf_int]
  exact_mod_cast (show (1 : ℤ) ≤ |(i.val : ℤ) - j.val| by rw [le_abs]; omega)

private lemma avoid_of_sample {ι Z : Type*} [Fintype ι] [Fintype Z] (w : World)
    (x : Z → ι → ℂ) (i : Z → ι) {n : ℕ} (hn : Fintype.card Z < n)
    (t : Fin n → ℂ) (ht : ∀ k, t k ∈ alg ∧ w.v (t k) ≤ 1)
    (sep : ∀ k l, k ≠ l → 1 ≤ w.loss n * w.v (t k - t l)) :
    ∃ a : ι → ℂ, (∀ j, a j ∈ alg ∧ w.v (a j) ≤ 1) ∧
      ∀ z, w.v (x z (i z)) ≤ exp (winf (log (2 * n)) w) * w.v (∑ j, a j * x z j) := by
  classical
  have hn' : 0 < n := (Nat.zero_le _).trans_lt hn
  have loss_pos (r : ℝ) (hr : 0 < r) : 0 < w.loss r := by
    cases w
    · exact hr
    · exact zero_lt_one
  have en : exp (winf (log (2 * n)) w) = w.loss n * w.loss 2 := by
    cases w
    · exact (exp_log (by positivity : 0 < 2 * (n : ℝ))).trans (mul_comm ..)
    · exact exp_zero.trans (one_mul _).symm
  rw [en]
  let v (z) (f : ι → Fin n) := ∑ j, t (f j) * x z j
  let bad z f := w.loss n * w.loss 2 * w.v (v z f) < w.v (x z (i z))
  obtain ⟨f, hf⟩ := avoid_event (by simpa using hn) i bad (by
    intro z f g hf hg he
    funext j
    by_cases hj : j = i z
    · subst j
      by_contra hne
      have eq : v z f - v z g = (t (f (i z)) - t (g (i z))) * x z (i z) := by
        unfold v
        rw [← sum_sub_distrib, sum_eq_single (i z), sub_mul]
        · intro k _ hk
          rw [he k hk, sub_self]
        · simp
      have contra := calc
        w.v (x z (i z)) ≤ w.loss n * w.v (t (f (i z)) - t (g (i z))) * w.v (x z (i z)) :=
          le_mul_of_one_le_left (w.v.nonneg _) (sep _ _ hne)
        _ ≤ w.loss n * (w.loss 2 * max (w.v (v z f)) (w.v (v z g))) := by
          rw [mul_assoc, ← map_mul, ← eq]
          exact mul_le_mul_of_nonneg_left (w.v_sub ..) (loss_pos _ (by positivity)).le
        _ < w.v (x z (i z)) := by
          rw [← mul_assoc]
          rcases max_choice (w.v (v z f)) (w.v (v z g)) with h | h <;> rw [h]
          · exact hf
          · exact hg
      exact lt_irrefl _ contra
    · exact he j hj)
  exact ⟨t ∘ f, fun j => ht _, fun z => le_of_not_gt (hf z)⟩

/-- One small argument witnessing all the linear forms. -/
lemma avoid {ι Z : Type*} [Fintype ι] [Fintype Z] (w : World)
    (x : Z → ι → ℂ) (i : Z → ι) :
    ∃ a : ι → ℂ, (∀ j, a j ∈ alg ∧ w.v (a j) ≤ 1) ∧
      ∀ z, w.v (x z (i z)) ≤
        exp (winf (log (2 * (Fintype.card Z + 1))) w) * w.v (∑ j, a j * x z j) := by
  rw [← Nat.cast_add_one]
  cases w with
  | inf g =>
      obtain ⟨_, ht, hs⟩ := archSample g (Fintype.card Z + 1) (Nat.succ_pos _)
      exact avoid_of_sample _ x i (Nat.lt_succ_self _) _ ht hs
  | @fin q e =>
      obtain ⟨_, _, h⟩ := enlargeResidue ⊥ ∅
      obtain ⟨L, _, _, _, _, hr⟩ := h (Fintype.card Z + 1) (Nat.succ_pos _) q
      obtain ⟨_, ht, hs⟩ := (hr q (mem_insert_self ..)).2.mono (le_alg L) le_rfl e
      exact avoid_of_sample _ x i (Nat.lt_succ_self _) _ ht fun k l h => by
        rw [World.loss_fin, one_mul]
        exact (hs k l h).ge

end SAV.Volume
