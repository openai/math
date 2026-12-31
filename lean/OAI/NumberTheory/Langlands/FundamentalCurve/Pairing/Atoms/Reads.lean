module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Atoms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Finite dyadic readings
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)
open Set Forms _root_.MeasureTheory
open scoped symmDiff

namespace Atoms

variable {d s} {i : P.I} {a : ℕ → ℕ → d.R} (h : Atoms d s i a)
  {n m : ℕ} {x y : d.R} {S T : Set ℝ}

/-- Exact reading tested on atoms. -/
def Reads (_h : Atoms d s i a) (n : ℕ) (S : Set ℝ) (x : d.R) : Prop :=
  ∀ j < 2^n,
    (cell n j ⊆ S ∧ a n j * x = a n j) ∨
    (cell n j ⊆ Sᶜ ∧ a n j * x = 0)

include h in
theorem mul_parent (n j : ℕ) :
    a (n+1) j * a n (j/2) = a (n+1) j := by
  rw [h.split n, mul_add, h.mul, h.mul]
  split_ifs <;> try omega
  all_goals simp

variable {h}

theorem Reads.mono (hr : h.Reads n S x) (hle : n ≤ m) : h.Reads m S x := by
  induction m, hle using Nat.le_induction with
  | base => exact hr
  | succ m _ ih =>
    intro j hj
    rw [pow_succ] at hj
    have he := h.mul_parent m j
    rcases ih (j/2) (by omega) with ⟨hs,hx⟩|⟨hs,hx⟩
    · exact .inl ⟨(cell.sub_parent m j).trans hs, by rw [← he, mul_assoc, hx]⟩
    · exact .inr ⟨(cell.sub_parent m j).trans hs, by rw [← he, mul_assoc, hx, mul_zero]⟩

theorem Reads.compl (hr : h.Reads n S x) : h.Reads n Sᶜ (1-x) := by
  intro j hj
  rw [compl_compl, mul_sub, mul_one]
  rcases hr j hj with ⟨hs,hx⟩|⟨hs,hx⟩
  · exact .inr ⟨hs, by rw [hx, sub_self]⟩
  · exact .inl ⟨hs, by rw [hx, sub_zero]⟩

theorem Reads.inter (hr : h.Reads n S x) (hr' : h.Reads n T y) :
    h.Reads n (S ∩ T) (x*y) := by
  intro j hj
  rw [← mul_assoc]
  rcases hr j hj with ⟨hs,hx⟩|⟨hs,hx⟩
  · rw [hx]
    rcases hr' j hj with ⟨ht,hy⟩|⟨ht,hy⟩
    · exact .inl ⟨subset_inter hs ht, hy⟩
    · exact .inr ⟨fun _ hz he => ht hz he.2, hy⟩
  · exact .inr ⟨fun _ hz he => hs hz he.1, by rw [hx, zero_mul]⟩

/-- Clear finite reading. -/
structure Dyadic (h : Atoms d s i a) (S : Set ℝ) (x : d.R) : Prop where
  measurable : MeasurableSet S
  mem : x ∈ d.onWord {i}
  clear : s.Clear x
  reads : ∃ n, h.Reads n S x

theorem dyadic_cell (h : Atoms d s i a) (n j : ℕ) :
    h.Dyadic (cell n j) (a n j) := by
  refine ⟨cell.measurable .., h.mem .., h.clear .., n, fun k _ ↦ ?_⟩
  rw [h.mul]
  split
  · subst k; exact .inl ⟨Subset.rfl,rfl⟩
  · exact .inr ⟨(cell.disjoint ‹k ≠ j› n).subset_compl_right, rfl⟩

variable [s.Play d]

theorem dyadic_disjoint (h : Atoms d s i a) (hs : MeasurableSet S)
    (hd : Disjoint (Ioc 0 1) S) : h.Dyadic S 0 :=
  ⟨hs, zero_mem _, s.clear_zero, 0, fun _ hj =>
    .inr ⟨(cell.sub_root hj).trans hd.subset_compl_right, mul_zero _⟩⟩

theorem dyadic_empty (h : Atoms d s i a) : h.Dyadic ∅ 0 :=
  h.dyadic_disjoint .empty (by simp)

theorem Dyadic.compl (hr : h.Dyadic S x) : h.Dyadic Sᶜ (1-x) :=
  ⟨hr.measurable.compl, sub_mem (one_mem _) hr.mem, s.clear_one.sub hr.clear,
    hr.reads.imp fun _ hu => hu.compl⟩

theorem Dyadic.inter (hr : h.Dyadic S x) (hr' : h.Dyadic T y) : h.Dyadic (S ∩ T) (x*y) := by
  obtain ⟨n,hx⟩ := hr.reads
  obtain ⟨m,hy⟩ := hr'.reads
  exact ⟨hr.measurable.inter hr'.measurable, mul_mem hr.mem hr'.mem, hr.clear.mul hr'.clear, _,
    (hx.mono (le_max_left n m)).inter (hy.mono (le_max_right n m))⟩

theorem rank_le_prob (h : Atoms d s i a) (hs : MeasurableSet S)
    (n : ℕ) (hx : ∀ j < 2^n, a n j * x = 0 ∨ cell n j ⊆ S) :
    s.rank x ≤ probability.real S := by
  have main (m : ℕ) (hle : m ≤ n) :
      ∀ j < 2^m, s.rank (a m j * x) ≤ probability.real (cell m j ∩ S) := by
    induction hle using Nat.decreasingInduction with
    | self =>
      intro j hj
      rcases hx j hj with he|hc
      · rw [he, s.rank_zero]
        exact measureReal_nonneg
      · rw [inter_eq_self_of_subset_left hc, cell.prob hj]
        exact (s.mul.rank_left ..).trans (h.rank ..)
    | of_succ m _ ih =>
      intro j hj
      have hd : Disjoint (cell (m+1) (2*j)) (cell (m+1) (2*j+1)) :=
        cell.disjoint (by omega) _
      rw [h.split, add_mul, cell.split, union_inter_distrib_right, measureReal_union
        (hd.mono inter_subset_left inter_subset_left) ((cell.measurable ..).inter hs)]
      rw [pow_succ] at ih
      exact (s.rank_add ..).trans (add_le_add (ih _ (by omega)) (ih _ (by omega)))
  have hr := main 0 (Nat.zero_le _) 0 (by simp)
  rw [h.root, one_mul] at hr
  exact hr.trans (measureReal_mono inter_subset_right)

theorem Dyadic.lip (hr : h.Dyadic S x) (hr' : h.Dyadic T y) :
    s.rank (x-y) ≤ probability.real (S ∆ T) := by
  obtain ⟨n,hx⟩ := hr.reads
  obtain ⟨m,hy⟩ := hr'.reads
  apply h.rank_le_prob (hr.measurable.symmDiff hr'.measurable) (max n m)
  intro j hj
  rcases hx.mono (le_max_left n m) j hj with ⟨hs,he⟩|⟨hs,he⟩ <;>
    rcases hy.mono (le_max_right n m) j hj with ⟨ht,he'⟩|⟨ht,he'⟩
  · left; rw [mul_sub, he, he', sub_self]
  · exact .inr (fun _ hz => .inl ⟨hs hz,ht hz⟩)
  · exact .inr (fun _ hz => .inr ⟨ht hz,hs hz⟩)
  · left; rw [mul_sub, he, he', sub_self]

end Atoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
