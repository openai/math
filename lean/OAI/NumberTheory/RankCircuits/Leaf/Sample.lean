module

public import OAI.NumberTheory.RankCircuits.Leaf.Channel

/-! Sampling finite laws by a uniform ticket. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

variable {A P : Type*} [Finite P] [Nonempty P]

theorem event_unif_card (S : P → Prop) :
    (unif P).event S = Nat.card {p // S p} / (Nat.card P : ℝ) := by
  classical
  let := Fintype.ofFinite P
  simp [Prob.event, Prob.avg_eq_sum, Nat.card_eq_fintype_card, div_eq_mul_inv,
    Fintype.card_subtype, ← Finset.sum_filter]

theorem mass_law_card (f : P → A) (a : A) :
    (law f).mass a = Nat.card {p // f p = a} / (Nat.card P : ℝ) := by
  rw [law,Prob.mass_map,event_unif_card]

namespace Prob
variable [Finite A] (q : Prob A)

omit [Nonempty P] in
theorem exists_sample :
    ∃ f : P → A, ∀ a, ⌊q.mass a * Nat.card P⌋₊ ≤ Nat.card {p // f p = a} := by
  classical
  let := Fintype.ofFinite A
  let k a := ⌊q.mass a * Nat.card P⌋₊
  have h : (∑ a, (k a : ℝ)) ≤ Nat.card P := calc
    _ ≤ ∑ a, q.mass a * Nat.card P := Finset.sum_le_sum fun a _ =>
      Nat.floor_le (mul_nonneg (q.mass_nonneg a) (by positivity))
    _ = _ := by simp [← Finset.sum_mul]
  have c : Nat.card (Σ a, Fin (k a)) ≤ Nat.card P := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    exact_mod_cast h

  let := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  refine ⟨Function.extend e Sigma.fst (fun _ => q.nonempty.some), fun a => ?_⟩
  change k a ≤ _
  rw [← Nat.card_fin (k a)]
  refine Nat.card_le_card_of_injective (fun i => ⟨e ⟨a,i⟩, e.injective.extend_apply ..⟩) ?_
  intro i j hij
  simpa using (e.injective (congrArg Subtype.val hij))

def sample (q : Prob A) : P → A := q.exists_sample.choose

theorem tv_sample :
    q.tv (law (q.sample (P:=P))) ≤ Nat.card A / (Nat.card P : ℝ) := by
  have p : 0 < (Nat.card P : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let := Fintype.ofFinite A
  classical
  suffices ∀ s, q.event s - (law (q.sample (P:=P))).event s ≤ Nat.card A / (Nat.card P : ℝ) from this _
  intro s
  rw [event_eq,event_eq,avg_eq_sum,avg_eq_sum,← Finset.sum_sub_distrib]
  conv_rhs => rw [Nat.card_eq_fintype_card,div_eq_mul_inv,← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  rw [← sub_mul,mass_law_card]
  split
  · rw [mul_one,← one_div,sub_le_iff_le_add,← add_div]
    apply (le_div_iff₀ p).mpr
    rw [add_comm]
    exact (Nat.lt_floor_add_one _).le.trans
      (by gcongr; exact q.exists_sample.choose_spec a)
  · rw [mul_zero]; positivity


omit [Nonempty P] in
@[simp] theorem sample_point (a : A) (p : P) : (point a).sample p = a := by
  classical
  have h := ((point a).exists_sample (P:=P)).choose_spec a
  let := Fintype.ofFinite P
  simp [mass_point, Nat.card_eq_fintype_card] at h
  by_contra e
  exact (Fintype.card_subtype_lt (p:=fun x => (point a).sample x = a) e).not_ge h

end Prob
end OAI.NumberTheory.RankCircuits.Leaf
