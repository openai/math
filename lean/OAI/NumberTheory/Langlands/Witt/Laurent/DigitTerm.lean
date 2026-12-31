module

public import OAI.NumberTheory.Langlands.Witt.Laurent.DigitSplit
public import OAI.NumberTheory.Langlands.TeichMul

/-!
# Finite subsums of Teichmüller expansions
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Witt.Laurent

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [PerfectRing R p] [AG.ZeroCast R p]

lemma exists_mask (P : ℤ → Prop) [DecidablePred P] (x : Laurent p R) :
    ∃ y : Laurent p R, ∀ i, y.digit i = if P i then x.digit i else 0 := by
  obtain ⟨a, ha⟩ := x.eventually_digit_zero
  exact exists_digit _ ⟨a, fun i hi => by simp [ha i hi]⟩

lemma digit_sub_mask (P : ℤ → Prop) [DecidablePred P] {x y : Laurent p R}
    (h : ∀ i, y.digit i = if P i then x.digit i else 0) (i : ℤ) :
    (x-y).digit i = if P i then 0 else x.digit i := by
  obtain ⟨z, hz⟩ := exists_mask (fun j => ¬ P j) x
  have : x-y = z := by
    rw [sub_eq_iff_eq_add]
    refine ext_digit fun j => ?_
    rw [digit_add_of_disjoint]
    · by_cases hj : P j <;> simp [hz, h, hj]
    · intro k
      by_cases hk : P k <;> simp [hz, h, hk]
  rw [this, hz, ite_not]

/-- A single term of a Teichmüller expansion. -/
def digitTerm (x : Laurent p R) (i : ℤ) :=
  pz p R i * teich p (x.digit i)

lemma digit_digitTerm_mul (x y : Laurent p R) (i j : ℤ) :
    (x.digitTerm i * y).digit j = x.digit i * y.digit (j-i) := by
  rw [digitTerm, mul_assoc, digit_pz_mul, digit_teich_mul]

lemma digit_digitTerm (x : Laurent p R) (i j : ℤ) :
    (x.digitTerm i).digit j = if j = i then x.digit j else 0 := by
  simp only [digitTerm, digit_pz_mul, digit_teich, sub_eq_zero]
  split
  · subst j; rfl
  · rfl

lemma digit_sub_digitTerm (x : Laurent p R) (i j : ℤ) :
    (x - x.digitTerm i).digit j = if j = i then 0 else x.digit j :=
  digit_sub_mask (fun k => k = i) (digit_digitTerm x i) j

lemma digit_sum_digitTerm (x : Laurent p R) (s : Finset ℤ) (j : ℤ) :
    (∑ i ∈ s, x.digitTerm i).digit j = if j ∈ s then x.digit j else 0 := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, digit_add_of_disjoint]
    · rw [digit_digitTerm, ih]
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]
    · intro k
      by_cases hk : k = i <;> simp [digit_digitTerm, ih, hk, hi]

lemma digit_sub_sum_digitTerm (x : Laurent p R) (s : Finset ℤ) (j : ℤ) :
    (x - ∑ i ∈ s, x.digitTerm i).digit j = if j ∈ s then 0 else x.digit j :=
  digit_sub_mask (fun k => k ∈ s) (digit_sum_digitTerm x s) j

lemma exists_fil_sub_sum_digitTerm (x : Laurent p R) (k : ℤ) :
    ∃ s : Finset ℤ, (x - ∑ i ∈ s, x.digitTerm i).Fil k := by
  obtain ⟨a, ha⟩ := x.exists_fil
  refine ⟨Finset.Ico a k, fun j hj => ?_⟩
  rw [digit_sub_sum_digitTerm]
  split
  · rfl
  · rename_i h
    exact ha j (lt_of_not_ge fun h' => h (Finset.mem_Ico.mpr ⟨h', hj⟩))

end OAI.NumberTheory.Langlands.Witt.Laurent
