module

public import OAI.NumberTheory.Langlands.LMS.MaxAPI
public import OAI.NumberTheory.Langlands.LMS.Test
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.NumberTheory.Langlands.ConeContraction
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.TestGeometry

/-!
# Synchronized generic system from samples subject to a budget

First step: deterministic pairings with tests, across aggregates and samples,
from the large-test limit of the budget.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type}

/-- Families of seed points carrying quote excesses, closed under tensoring,
and supplying points on each positive dilation of each seeded family. -/
structure Seeds (M : I → LMS C) where
  cap {A} : (∀ i, M i A) → ℝ → Prop
  test {A} (m : Test A) : cap (fun i => m.eval (M i)) 0
  mul {A B} {x : ∀ i, M i A} {y : ∀ i, M i B} {c d} (hx : cap x c) (hy : cap y d) :
    cap (fun i => (M i).mul (x i) (y i)) (c + d)
  scale {A} {x : ∀ i, M i A} {c} (hx : cap x c) (t : ℝ) (ht : 0 < t) :
    ∃ d, cap (fun i => dilate t (x i)) d

namespace Seeds

variable {M : I → LMS C} (q : Seeds M)

/-- Generic witness. It is pure. -/
structure Generic where
  G : LMS C
  cone : G.Cone
  pure : G.Pure
  e (i) : G.Embedding (M i)
  hit {A} {x : ∀ i, M i A} {c} (hx : q.cap x c) : ∃ y, ∀ i, e i y = x i
  gen : G.Generates fun y => ∃ c, q.cap (fun i => e i y) c

variable [Fintype I] {T : I → LMS C}
  (R : ∀ i, (M i).Solar (T i)) (p : ∀ i A, M i A)

def BudgetAt (i : I) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L} (d : (M i).Disintegration μ L) : Prop :=
  ∀ {A} {x : ∀ i, M i A} {c}, q.cap x c → ∀ m : Test A,
    ∀ᵐ ω ∂μ, pairing (x i) (p i A) +
      ∑ j, (R j).J (x j) (R j (m.eval (M j))) ≤
      c + pairing (d.rep (x i) ω) (d.rep (coneAdd (p i A)
        (dilate (Fintype.card I) (m.eval (M i)))) ω)

def Budget : Prop :=
  ∀ i, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (L : Ω → LMS C) (d : (M i).Disintegration μ L),
    (∀ ω, (L ω).Cone) ∧ (∀ ω, (L ω).Pure) ∧ q.BudgetAt R p i d

variable {q R p} {A : Row C} {x : ∀ i, M i A} {c : ℝ}

lemma Budget.bound (h : q.Budget R p) (i) (hx : q.cap x c) (m : Test A) :
    pairing (x i) (p i A) + ∑ j, (R j).J (x j) (R j (m.eval (M j))) ≤
      c + pairing (x i) (coneAdd (p i A) (dilate (Fintype.card I) (m.eval (M i)))) := by
  obtain ⟨_, _, _, _, _, d, _, _, b⟩ := h i
  exact (Average.const _).le ((Average.const _).add (d.avg_pairing ..)) (b hx m)

variable [JTheory.{0}] [∀ i, (M i).Cone] {i : I}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → LMS C} [∀ ω, (L ω).Cone] {d : (M i).Disintegration μ L}

private lemma limit (b : q.BudgetAt R p i d) (hx : q.cap x c) (m : Test A) :
    ∀ᵐ ω ∂μ, ∑ j, pairing (x j) (m.eval (M j)) ≤
      (Fintype.card I) * pairing (d.rep (x i) ω) (d.rep (m.eval (M i)) ω) := by
  let N : ℝ := Fintype.card I
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let K := ∑ j, pairing (x j) (m.eval (M j))
  let P := d.rep (p i A)
  let X := d.rep (x i)
  let Y := d.rep (m.eval (M i))
  suffices h : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t:ℝ) * (K - N * pairing (X ω) (Y ω)) ≤
      c - pairing (x i) (p i A) + dist (P ω) 0 * dist (X ω) 0 by
    filter_upwards [ae_all_iff.2 h] with ω hω
    by_contra! hpos
    obtain ⟨n, hn'⟩ := exists_nat_gt ((c - pairing (x i) (p i A) + dist (P ω) 0 * dist (X ω) 0)
      / (K - N * pairing (X ω) (Y ω)))
    exact hn'.not_ge ((le_div_iff₀ (sub_pos.mpr hpos)).mpr (hω n))
  intro t
  have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have eval (j) : (m.scale t).eval (M j) = dilate t (m.eval (M j)) :=
    (m.dilate_eval _ ht).symm
  have hb := b hx (m.scale t)
  simp only [eval] at hb
  have hd : d.Rel (coneAdd (p i A) (dilate N (dilate t (m.eval (M i)))))
      (fun ω => coneAdd (P ω) (dilate N (dilate t (Y ω)))) :=
    ((d.rel_rep _).interp (((d.rel_rep _).dilate t).dilate N) _).dilate _
  have lo : t * K ≤ ∑ j, (R j).J (x j) (R j (dilate t (m.eval (M j)))) := by
    unfold K
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← pairing_dilate_right _ _ ht]
    exact (R j).laws.pairing_le ..
  filter_upwards [hb, hd] with ω hb hd
  rw [hd] at hb
  have aux := (abs_le.mp (abs_pairing_sub_le
    (coneAdd (P ω) (dilate N (dilate t (Y ω)))) (dilate N (dilate t (Y ω))) (X ω))).2
  rw [dist_coneAdd_right, pairing_dilate _ _ hn, pairing_dilate _ _ ht, pairing_comm,
      pairing_comm (Y ω)] at aux
  linarith only [hb, aux, lo]

private lemma total (h : q.Budget R p) (hx : q.cap x c) (m : Test A) (i) :
    ∑ j, pairing (x j) (m.eval (M j)) =
      (Fintype.card I) * pairing (x i) (m.eval (M i)) := by
  apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun _ : I => ∑ j, pairing (x j) (m.eval (M j)))
    (g := fun i => (Fintype.card I) * pairing (x i) (m.eval (M i))) ?_).mp ?_ i (Finset.mem_univ i)
  · intro i _
    obtain ⟨_, _, _, _, _, d, _, _, b⟩ := h i
    exact (Average.const _).le ((d.avg_pairing ..).const_mul _) (limit b hx m)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

lemma Budget.global (h : q.Budget R p) (hx : q.cap x c) (m : Test A) (i j) :
    pairing (x i) (m.eval (M i)) = pairing (x j) (m.eval (M j)) := by
  have : Nonempty I := ⟨i⟩
  have := Fintype.card_pos (α := I)
  exact mul_left_cancel₀ (by positivity) ((total h hx m i).symm.trans (total h hx m j))

lemma Budget.forced (h : q.Budget R p) (b : q.BudgetAt R p i d)
    (hx : q.cap x c) (m : Test A) :
    ∀ᵐ ω ∂μ, pairing (x i) (m.eval (M i)) =
      pairing (d.rep (x i) ω) (d.rep (m.eval (M i)) ω) := by
  have : Nonempty I := ⟨i⟩
  have := Fintype.card_pos (α := I)
  refine ((Average.const _).eq_iff (d.avg_pairing ..) ?_).mp rfl
  filter_upwards [limit b hx m] with ω hω
  rw [total h hx m i] at hω
  exact le_of_mul_le_mul_left hω (by positivity)

end Seeds
end OAI.NumberTheory.Langlands.LMS
