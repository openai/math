module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Light
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Repartitioning light weights

If the total weight among authorized edges covers a whole bin, we can
repartition so that bin gets only authorized edges.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Finset
open scoped Classical

variable {A J : Type} {w : A → ℝ} {r : ℝ}

private theorem select (hs : ∀ i, w i ≤ r) (hr : 0 ≤ r)
    {s : Finset A} {m : ℝ} (hm : 0 ≤ m) (h : m ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, m - r ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Subset.rfl,(sub_le_self _ hr).trans h, by simpa⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rcases le_total (∑ j ∈ s, w j) m with ha | ha
    · exact ⟨s,subset_insert ..,by linarith [hs i],ha⟩
    obtain ⟨t,st,b⟩ := ih ha
    exact ⟨t,Subset.trans st (subset_insert ..),b⟩

private noncomputable def score (s : Finset A) (w : A → ℝ) (f : A → J) (j : J) :=
  ∑ i ∈ s, if f i = j then w i else 0

variable [Fintype J]

private theorem fill (z : J) (hne : ∃ j, j ≠ z)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w i ≤ r) (hr : 0 ≤ r)
    (s : Finset A) :
    ∃ f : A → J, (∀ i, f i ≠ z) ∧
      ∀ j, j ≠ z → ∀ k, k ≠ z → score s w f j ≤ score s w f k + r := by
  obtain ⟨k₀,hk⟩ := hne
  induction s using Finset.induction_on with
  | empty => exact ⟨_, fun _ => hk, by simp [score,hr]⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hb⟩ := ih
    obtain ⟨l,hl,hmin⟩ := exists_min_image (univ.erase z) (score s w f)
      ⟨k₀, mem_erase.mpr ⟨hk,mem_univ _⟩⟩
    let g := Function.update f i l
    have eq (j) : score (insert i s) w g j =
        (if l = j then w i else 0) + score s w f j := by
      rw [score, sum_insert hi, show g i = l by simp [g]]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      have ne : x ≠ i := by rintro rfl; contradiction
      simp [g,ne]
    refine ⟨g,fun x => ?_,fun j hj k hk => ?_⟩
    · by_cases e : x = i
      · simpa [g,e] using (mem_erase.mp hl).1
      simpa [g,e] using hf x
    rw [eq,eq]
    have := hmin k (mem_erase.mpr ⟨hk,mem_univ _⟩)
    have big := hb j hj k hk
    split_ifs <;> subst_vars <;> linarith [hs i, hw i]

private theorem close (x : J → ℝ) {m : ℝ} (z : J) (hr : 0 ≤ r)
    (hz : |x z - m| ≤ r)
    (hb : ∀ j, j ≠ z → ∀ k, k ≠ z → x j ≤ x k + r)
    (hs : |∑ j, (x j - m)| ≤ Fintype.card J * r) (i : J) :
    |x i - m| ≤ 4*r := by
  by_cases hi : i = z
  · subst i; linarith
  let s := univ.erase z
  have hs' : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast (card_pos.mpr (show s.Nonempty from ⟨i,by simp [s,hi]⟩))
  have dev : |∑ j ∈ s, (x j - m)| ≤ (s.card : ℝ)*r + 2*r := by
    have card : (s.card : ℝ) + 1 = Fintype.card J := by
      exact_mod_cast card_erase_add_one (mem_univ z)
    rw [← card, ← add_sum_erase univ _ (mem_univ z)] at hs
    rw [abs_le] at *
    constructor <;> linarith
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < s.card)
  have e : (s.card : ℝ) * (x i - m) = ∑ _j ∈ s, (x i - m) := by simp [mul_sub]
  rw [← abs_of_nonneg (show (0:ℝ) ≤ s.card by positivity)] -- RHS too
  rw [← abs_mul, e, abs_of_nonneg (show (0:ℝ) ≤ s.card by positivity)]
  have step : |∑ _j ∈ s, (x i - m) - ∑ j ∈ s, (x j - m)| ≤ (s.card : ℝ)*r := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    have hj := (mem_erase.mp hj).1
    rw [abs_le]; constructor <;> linarith [hb j hj i hi, hb i hi j hj]
  rw [abs_le] at step dev ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right hs' hr]

public theorem assign [Fintype A] (z : J) (hne : ∃ j, j ≠ z)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w i ≤ r) (hr : 0 ≤ r)
    {s : Finset A} {m : ℝ} (hm : 0 ≤ m) (h : m ≤ ∑ i ∈ s, w i)
    (ht : |∑ i, w i - (Fintype.card J : ℝ) * m| ≤ Fintype.card J * r) :
    ∃ f : A → J, (∀ i, f i = z → i ∈ s) ∧
      ∀ j, |∑ i with f i = j, w i - m| ≤ 4*r := by
  obtain ⟨t,ts,lo,hi⟩ := select hs hr hm h
  obtain ⟨g,gz,gb⟩ := fill z hne hw hs hr tᶜ
  let f (i) := if i ∈ t then z else g i
  have iff (i) : f i = z ↔ i ∈ t := by by_cases e : i ∈ t <;> simp [f,e,gz]
  refine ⟨f, fun i e => ts ((iff i).mp e), ?_⟩
  let x (j) := ∑ i with f i = j, w i
  have xb {j} (hj : j ≠ z) : x j = score tᶜ w g j := by
    rw [score,←sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    by_cases e : i ∈ t <;> simp [f,e,Ne.symm hj]
  refine close x z hr ?_ (fun j hj k hk => by rw [xb hj,xb hk]; exact gb j hj k hk) ?_
  · have : x z = ∑ i ∈ t, w i :=
      sum_congr (by ext; simp [iff]) (fun _ _ => rfl)
    rw [this,abs_le]; constructor <;> linarith
  · rw [sum_sub_distrib]
    have : ∑ j, x j = ∑ i, w i := by
      simp only [x,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (f i)]
      · simp
      · exact fun j _ hj => ite_eq_right (Ne.symm hj)
      · simp
    simpa only [this,sum_const,card_univ,nsmul_eq_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
