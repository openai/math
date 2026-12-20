module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho

/-!
# Endomorphism algebra in components
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR Classical

variable {C : Stage}

structure Tiles (X : C.Obj) (ι : Type*) [Fintype ι] where
  e : ι → (X ⟶ₒ X)
  ortho : Ortho e
  sum_one : ∑ i, e i = 1

namespace Tiles

variable {X : C.Obj} {ι : Type*} [Fintype ι] (T : Tiles X ι)
  {a b : X ⟶ₒ X}

def cell (a : X ⟶ₒ X) (i j : ι) := T.e i * a * T.e j

lemma sum_cell (a : X ⟶ₒ X) : ∑ i, ∑ j, T.cell a i j = a := by
  simp [cell, ← Finset.mul_sum, ← Finset.sum_mul, T.sum_one]

lemma ext (h : ∀ i j, T.cell a i j = T.cell b i j) : a = b := by
  rw [← T.sum_cell a, ← T.sum_cell b]
  simp only [h]

lemma cell_mul (a b : X ⟶ₒ X) (i k : ι) :
    T.cell (a * b) i k = ∑ j, T.cell a i j * T.cell b j k := by
  unfold cell
  have e : ∑ j, T.e j * T.e j = 1 := by simpa only [T.ortho.sq] using T.sum_one
  calc
    _ = (T.e i * a) * (∑ j, T.e j * T.e j) * (b * T.e k) := by simp [e,mul_assoc]
    _ = _ := by simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]

lemma path {i k} (h : T.cell (a*b) i k ≠ 0) :
    ∃ j, T.cell a i j ≠ 0 ∧ T.cell b j k ≠ 0 := by
  rw [T.cell_mul] at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩

def keep (R : ι → ι → Prop) (a : X ⟶ₒ X) :=
  ∑ i, ∑ j, if R i j then T.cell a i j else 0

lemma keep_sub (R) (a b : X ⟶ₒ X) :
    T.keep R (a-b) = T.keep R a - T.keep R b := by
  simp only [keep,cell,mul_sub,sub_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp

lemma keep_add (R) (a b : X ⟶ₒ X) :
    T.keep R (a+b) = T.keep R a + T.keep R b :=
  (sub_eq_iff_eq_add.mp (by rw [← T.keep_sub,add_sub_cancel_right]))

lemma commute_keep {x} (he : ∀ i, Commute x (T.e i)) (ha : Commute x a) (R) :
    Commute x (T.keep R a) := by
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  split
  · exact ((he i).mul_right ha).mul_right (he j)
  · exact Commute.zero_right _

lemma stable_keep {U} (he : ∀ i, (T.e i).Stable U) (ha : a.Stable U) (R) :
    (T.keep R a).Stable U := by
  refine .sum fun i _ => .sum fun j _ => ?_
  split
  · exact ((he i).mul ha).mul (he j)
  · exact .zero

lemma cell_keep (R) (a : X ⟶ₒ X) (i j) [Decidable (R i j)] :
    T.cell (T.keep R a) i j = if R i j then T.cell a i j else 0 := by
  simp only [cell, keep, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · split_ifs
      · rw [← mul_assoc, ← mul_assoc, T.ortho.sq, mul_assoc, T.ortho.sq]
      · simp
    · intro j' _ h
      split
      · simp only [mul_assoc,T.ortho.mul h,mul_zero]
      · simp
  · intro i' _ h
    refine Finset.sum_eq_zero fun _ _ => ?_
    split
    · simp only [← mul_assoc,T.ortho.mul (Ne.symm h),zero_mul]
    · simp

variable {R : ι → ι → Prop}

lemma keep_eq_zero (h : ∀ i j, T.cell a i j ≠ 0 → ¬R i j) : T.keep R a = 0 :=
  T.ext fun i j => by rw [cell_keep]; simp [cell]; exact fun hr => not_ne_iff.mp fun he => h i j he hr

lemma keep_self (h : ∀ i j, T.cell a i j ≠ 0 → R i j) : T.keep R a = a :=
  T.ext fun i j => by rw [cell_keep]; split; rfl; exact (not_ne_iff.mp (mt (h i j) ‹_›)).symm

lemma keep_mul (h : ∀ i j k, T.cell a i j ≠ 0 → T.cell b j k ≠ 0 →
    (R i k ↔ R i j ∧ R j k)) :
    T.keep R (a*b) = T.keep R a * T.keep R b := by
  refine T.ext fun i k => ?_
  rw [cell_keep, cell_mul, cell_mul]
  simp_rw [cell_keep]
  split
  · rename_i hr
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : T.cell a i j = 0
    · simp [ha]
    by_cases hb : T.cell b j k = 0
    · simp [hb]
    obtain ⟨hij,hjk⟩ := (h i j k ha hb).mp hr
    rw [ite_eq_left hij, ite_eq_left hjk]
  · rename_i hr
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases ha : T.cell a i j = 0
    · simp [ha]
    by_cases hb : T.cell b j k = 0
    · simp [hb]
    rcases not_and_or.mp ((h i j k ha hb).not.mp hr) with h|h <;> simp [h]

variable {s : Finset ι}

def screen (s : Finset ι) := ∑ j ∈ s, T.e j

lemma cell_screen_mul (s) (a : X ⟶ₒ X) (i j : ι) [Decidable (i ∈ s)] :
    T.cell (T.screen s * a) i j = if i ∈ s then T.cell a i j else 0 := by
  rw [cell, ← mul_assoc, screen, Finset.mul_sum]
  split
  · rw [Finset.sum_eq_single_of_mem i ‹_› (fun _ _ h => T.ortho.mul (Ne.symm h)), T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero, zero_mul, zero_mul]
    intro k hk; exact T.ortho.mul (by rintro rfl; contradiction)

lemma cell_mul_screen (s) (a : X ⟶ₒ X) (i j : ι) [Decidable (j ∈ s)] :
    T.cell (a * T.screen s) i j = if j ∈ s then T.cell a i j else 0 := by
  rw [cell, ← mul_assoc, mul_assoc, screen, Finset.sum_mul]
  split
  · rw [Finset.sum_eq_single_of_mem j ‹_› (fun _ _ h => T.ortho.mul h), T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero, mul_zero]
    intro k hk; exact T.ortho.mul (by rintro rfl; contradiction)

lemma keep_mul_screen (R) (a : X ⟶ₒ X) (s) :
    T.keep R (a * T.screen s) = T.keep R a * T.screen s :=
  T.ext fun i j => by
    rw [cell_keep,cell_mul_screen,cell_mul_screen,cell_keep]
    split_ifs <;> rfl

lemma cell_ne_of_screen {i j} (h : T.cell (a * T.screen s) i j ≠ 0) :
    j ∈ s ∧ T.cell a i j ≠ 0 := by
  rw [cell_mul_screen] at h
  split at h
  · exact ⟨‹_›, h⟩
  · contradiction

lemma keep_self_screen (h : ∀ i j, j ∈ s → T.cell a i j ≠ 0 → R i j) :
    T.keep R a * T.screen s = a * T.screen s := by
  rw [← keep_mul_screen]
  exact T.keep_self fun i j hij => (T.cell_ne_of_screen hij).elim (h i j)

lemma keep_restr_mul {κ : Sort*} {f : ι → κ} (a) (h : ∀ j k, k ∈ s → T.cell b j k ≠ 0 → f j = f k) :
    let R i j := f i = f j
    T.keep R (a*b) * T.screen s = T.keep R a * b * T.screen s := by
  dsimp only
  rw [← T.keep_mul_screen, mul_assoc, T.keep_mul, T.keep_mul_screen,
    T.keep_self_screen h, mul_assoc]
  intro i j k _ hb
  rw [(T.cell_ne_of_screen hb).elim (h j k), and_iff_left rfl]

lemma cell_diag (hc : ∀ i, Commute a (T.e i)) {i j} (h : T.cell a i j ≠ 0) : i = j := by
  contrapose! h
  rw [cell, ← (hc _).eq, mul_assoc, T.ortho.mul h, mul_zero]

lemma map_screen {s' : Finset ι}
    (h : ∀ i j, j ∈ s → T.cell a i j ≠ 0 → i ∈ s') :
    a.map (T.screen s).range ≤ (T.screen s').range := by
  have e : T.screen s' * (a * T.screen s) = a * T.screen s := by
    refine T.ext fun i j => ?_
    rw [cell_screen_mul]
    split
    · rfl
    · exact (not_ne_iff.mp (fun he => ‹¬ _› ((T.cell_ne_of_screen he).elim (h i j)))).symm
  rw [← Hom.map_top, ← Hom.mul_map, ← e, Hom.mul_map]
  exact Hom.map_le_range ..

lemma screen_mono {s' : Finset ι} (h : s ⊆ s') :
    (T.screen s).range ≤ (T.screen s').range := by
  simpa using T.map_screen (a := 1) (fun _ _ hj hij =>
    (T.cell_diag (fun _ => .one_left _) hij).symm ▸ h hj)

lemma len_screen (s) : len (T.screen s).range = ∑ i ∈ s, len (T.e i).range :=
  T.ortho.len_sum_map (fun _ _ => Hom.Stable.top)

end Tiles
end OAI.NumberTheory.ShaFiniteness
