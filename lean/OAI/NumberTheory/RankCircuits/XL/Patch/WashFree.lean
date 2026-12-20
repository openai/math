module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Wash
noncomputable section

variable {α : Type}

/-! Smooth (no relations required) default tone. -/

namespace Tone

open Classical in
def free (α : Type) : Tone α α where
  val _ := 6
  pos _ := by decide
  color i j := if i = j then 1 else 0

theorem mass_free (l : Line α) : (free α).mass l = l.length * 6 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Weight.mass_cons, ih, List.length_cons, add_mul, one_mul, add_comm]
    cases i <;> rfl

theorem tail_free [DecidableEq α] (l : Line α) (i : α) :
    (free α).tail l i = l.count (some i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [tail_cons, Pi.add_apply, ih, List.count_cons, add_comm]
    cases x with
    | none => simp
    | some j =>
      by_cases h : j = i <;> simp [h, free]

private theorem counts_free [DecidableEq α] {l m : Line α}
    (h : (free α).tail l = (free α).tail m) (i : α) :
    l.count (some i) = m.count (some i) := by
  simpa [tail_free] using congrFun h i

theorem clear_free (α : Type) : (free α).Clear := by
  classical
  intro l m hl hm h
  apply Weight.mass_perm
  rw [List.perm_iff_count]
  rintro (_ | i)
  · rw [List.count_eq_zero_of_not_mem hl, List.count_eq_zero_of_not_mem hm]
  · exact counts_free h i


end Tone

theorem ties_free (p : Nat.Primes) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f : α → A) :
    Ties p (Tone.free α) f := by
  classical
  intro l m h h'
  rw [Tone.mass_free, Tone.mass_free] at h
  apply Dye.perm
  have aux {l m : Line α} (h : m.length ≤ l.length)
      (h' : (Tone.free α).tail l = (Tone.free α).tail m)
      (hn : l.count none ≤ m.count none) : l.Perm m := by
    refine List.Subperm.perm_of_length_le (List.subperm_ext_iff.mpr ?_) h
    rintro (_ | i) -
    · exact hn
    · exact (Tone.counts_free h' i).le
  rcases le_total (l.count none) (m.count none) with hx | hx
  · exact aux (by omega) h' hx
  · exact (aux (by omega) h'.symm hx).symm

end
end OAI.NumberTheory.RankCircuits.XL.Wash
