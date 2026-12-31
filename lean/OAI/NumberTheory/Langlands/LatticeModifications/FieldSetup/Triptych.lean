module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Slab

/-! # Subdividing a read slab for normal comparisons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

structure Triptych (ι : Type*) where
  index : ι
  lo : ℝ
  hi : ℝ

namespace Triptych

variable {ι : Type*} (a : Triptych ι)

abbrev Ix (ι : Type*) := ι ⊕ Bool

def band : Slab := ⟨a.lo,a.hi⟩

def proj : Ix ι → ι
  | .inl i => i
  | .inr _ => a.index

variable (w : ι → Slab)

open Classical in
/-- `inr true` for active band. -/
def split : Ix ι → Slab
  | .inl i => if i = a.index then ⟨(w i).start, a.lo⟩ else w i
  | .inr true => a.band
  | .inr false => ⟨a.hi,(w a.index).stop⟩

lemma split_index :
    a.split w (.inl a.index) = ⟨(w a.index).start, a.lo⟩ := by
  rw [split, ite_eq_left rfl]

lemma split_ne {i} (h : i ≠ a.index) :
    a.split w (.inl i) = w i := by
  rw [split, ite_eq_right h]

structure Good : Prop where
  start : (w a.index).start ≤ a.lo
  lo_hi : a.lo ≤ a.hi
  stop : a.hi ≤ (w a.index).stop

variable {a w}

namespace Good

variable (h : a.Good w) {p : ℕ} {u : ℝ} {k : ℤ}

include h

lemma hit {j} (hj : (a.split w j).Hit p k u) :
    (w (a.proj j)).Hit p k u := by
  rcases j with i|(_|_)
  · rcases eq_or_ne i a.index with rfl|hne
    · rw [split_index] at hj
      exact ⟨hj.1,hj.2.trans (h.lo_hi.trans h.stop)⟩
    · rwa [split_ne _ _ hne] at hj
  · exact ⟨(h.start.trans h.lo_hi).trans_lt hj.1,hj.2⟩
  · exact ⟨h.start.trans_lt hj.1,hj.2.trans h.stop⟩

open Classical in
lemma winner {j} (hj : (a.split w j).Hit p k u) :
    (if a.proj j = a.index ∧ a.lo < u + k * Digit.logP p then
      if u + k * Digit.logP p ≤ a.hi then Sum.inr true else .inr false
    else .inl (a.proj j)) = j := by
  rcases j with i|(_|_)
  · rw [proj, ite_eq_right]
    rintro ⟨rfl,lt⟩
    rw [split_index] at hj
    exact lt.not_ge hj.2
  · rw [ite_eq_left ⟨rfl,h.lo_hi.trans_lt hj.1⟩]; exact ite_eq_right hj.1.not_ge
  · rw [ite_eq_left ⟨rfl,hj.1⟩]; exact ite_eq_left hj.2

lemma cover (hw : Slab.Cover p w) : Slab.Cover p (a.split w) where
  nonneg j := by
    rcases j with i|(_|_)
    · rcases eq_or_ne i a.index with rfl|hne
      · rw [split_index]; exact sub_nonneg.mpr h.start
      · rw [split_ne _ _ hne]; exact hw.nonneg _
    · exact sub_nonneg.mpr h.stop
    · exact sub_nonneg.mpr h.lo_hi
  tile u := by
    apply existsUnique_of_exists_of_unique
    · obtain ⟨⟨i,k⟩,hi⟩ := (hw.tile u).exists
      rcases eq_or_ne i a.index with rfl|hne
      · by_cases he : u + k * Digit.logP p ≤ a.lo
        · exact ⟨(.inl a.index,k), by dsimp; rw [split_index]; exact ⟨hi.1,he⟩⟩
        rcases le_or_gt (u + k * Digit.logP p) a.hi with hi'|hi'
        · exact ⟨(.inr true,k), lt_of_not_ge he, hi'⟩
        · exact ⟨(.inr false,k), hi', hi.2⟩
      · exact ⟨(.inl i,k), by dsimp; rwa [split_ne _ _ hne]⟩
    · rintro ⟨j,k⟩ ⟨j',k'⟩ hj hj'
      dsimp only at hj hj'
      obtain ⟨he,rfl⟩ := hw.unique (h.hit hj) (h.hit hj')
      have := h.winner hj
      rw [he,h.winner hj'] at this
      rw [this]

end Good

/-- Extend to the split index by overriding band value. -/
def lift {α : Type*} (a : Triptych ι) (f : ι → α) (z : α) : Ix ι → α
  | .inr true => z
  | j => f (a.proj j)

variable [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E] (a) (w)
  (f : ι → E) (z : E)

private lemma sum_lift (g : ℝ → ℝ) :
    let r := fun w : Slab => g w.stop - g w.start
    ∑ j, r (a.split w j) • a.lift f z j =
      (∑ i, r (w i) • f i) + r a.band • (z - f a.index) := by
  classical
  intro r
  rw [Fintype.sum_sum_type, Fintype.sum_bool,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a.index),
    ← Finset.sum_erase_add _ (fun i => r (w i) • f i) (Finset.mem_univ a.index),
    add_assoc, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i hi => ?_)) ?_
  · rw [split_ne _ _ (Finset.mem_erase.mp hi).1]; rfl
  · rw [split_index]
    simp only [r,split,band,lift,proj,smul_sub,sub_smul]
    abel

lemma sum_length :
    ∑ j, (a.split w j).length • a.lift f z j =
      (∑ i, (w i).length • f i) + a.band.length • (z - f a.index) :=
  a.sum_lift w f z id

lemma sum_mass :
    ∑ j, (a.split w j).mass • a.lift f z j =
      (∑ i, (w i).mass • f i) + a.band.mass • (z - f a.index) :=
  a.sum_lift w f z Real.exp

end Triptych
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
