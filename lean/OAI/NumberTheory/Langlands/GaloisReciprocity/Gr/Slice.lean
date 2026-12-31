module

public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Presented abelian subquotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

variable {C : Ac} [Abel C]

/-- A presented layer in one abelian category. `Z` is separate
so that we can e.g. form direct sums. -/
structure Slice (X Z : C) where
  J : C
  i : Mor J X
  monic : i.Monic
  p : Mor J Z
  epic : p.Epic

namespace Slice

variable {X Y Z W : C} (s : Slice X Z)

def hi : Sb X := s.i.range

def lo : Sb X := s.i.push s.p.ker

theorem le : s.lo ≤ s.hi := s.i.push_le_range _

/-- Layer of a subobject. -/
def cut (u : Sb X) : Sb Z := s.p.push (s.i.pull u)

/-- Imprint on the ambient lattice. -/
def printCut (w : Sb Z) : Sb X := s.i.push (s.p.pull w)

theorem cut_mono : Monotone s.cut :=
  s.p.push_mono.comp s.i.pull_mono

theorem print_mono : Monotone s.printCut :=
  s.i.push_mono.comp s.p.pull_mono

theorem print_cut (u : Sb X) :
    s.printCut (s.cut u) = u ⊓ s.hi ⊔ s.lo := by
  rw [printCut, cut, Mor.pull_push, Mor.push_sup, Mor.push_pull]
  rfl

theorem cut_print (w : Sb Z) :
    s.cut (s.printCut w) = w := by
  rw [cut, printCut, s.monic.pull_push, s.epic.push_pull]

theorem print_bot : s.printCut ⊥ = s.lo := by rw [printCut, Mor.pull_bot, lo]
theorem print_top : s.printCut ⊤ = s.hi := by rw [printCut, Mor.pull_top, Mor.push_top, hi]

theorem print_le_print (x y : Sb Z) : s.printCut x ≤ s.printCut y ↔ x ≤ y :=
  ⟨fun h => by simpa only [cut_print] using s.cut_mono h, fun h => s.print_mono h⟩

theorem print_surj {u : Sb X} (h : s.lo ≤ u) (k : u ≤ s.hi) : s.printCut (s.cut u) = u := by
  rw [print_cut, inf_eq_left.mpr k, sup_eq_left.mpr h]

variable (t : Slice Y W)

/-- Sends the layer edges into layer edges. -/
structure Sends (f : Mor X Y) : Prop where
  lo : f.push s.lo ≤ t.lo
  hi : f.push s.hi ≤ t.hi

/-- The map descends on layers; or, a compatible pair of arrows. -/
def Carries (f : Mor X Y) (g : Mor Z W) : Prop :=
  ∃ k : Mor s.J t.J, s.i ≫ₐ f = k ≫ₐ t.i ∧ s.p ≫ₐ g = k ≫ₐ t.p

theorem carries_aid : s.Carries s (aid _) (aid _) :=
  ⟨aid _, by simp⟩

variable {s t}

theorem Sends.exists {f : Mor X Y} (h : s.Sends t f) : ∃ g, s.Carries t f g := by
  have hi : (s.i ≫ₐ f).range ≤ t.i.range := by rw [Mor.range_seq]; exact h.hi

  let k := t.monic.lift _ hi
  have he : s.i ≫ₐ f = k ≫ₐ t.i := (t.monic.lift_seq _ hi).symm
  have hlo : s.p.ker ≤ (k ≫ₐ t.p).ker := by
    rw [Mor.ker_seq, ← Mor.push_le_iff, ← t.monic.push_le_push,
      ← Mor.seq_push, ← he, Mor.seq_push]
    exact h.lo
  exact ⟨_, k, he, s.epic.seq_desc _ hlo⟩

variable {f : Mor X Y} {g : Mor Z W}

theorem Carries.unique {g' : Mor Z W}
    (h : s.Carries t f g) (h' : s.Carries t f g') : g = g' := by
  obtain ⟨k, he, hk⟩ := h
  obtain ⟨k', he', hk'⟩ := h'
  obtain rfl := t.monic.cancel.mp (he.symm.trans he')
  exact s.epic.cancel.mp (hk.trans hk'.symm)

theorem Carries.seq {A B : C} {u : Slice A B} {f' : Mor Y A} {g' : Mor W B}
    (h : s.Carries t f g) (h' : t.Carries u f' g') :
    s.Carries u (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨k, he, hk⟩ := h
  obtain ⟨k', he', hk'⟩ := h'
  refine ⟨k ≫ₐ k', ?_, ?_⟩
  · rw [← Mor.seq_assoc, he, Mor.seq_assoc, he', Mor.seq_assoc]
  · rw [← Mor.seq_assoc, hk, Mor.seq_assoc, hk', Mor.seq_assoc]

theorem Carries.push_cut (h : s.Carries t f g) (x : Sb X) :
    g.push (s.cut x) = t.cut (f.push (x ⊓ s.hi)) := by
  obtain ⟨k, he, hk⟩ := h
  rw [cut, cut, ← Mor.seq_push, hk, Mor.seq_push, hi,
    ← Mor.push_pull, ← Mor.seq_push s.i f, he, Mor.seq_push, t.monic.pull_push]

theorem Carries.push_cut_le (h : s.Carries t f g) (x : Sb X) :
    g.push (s.cut x) ≤ t.cut (f.push x) := by
  rw [h.push_cut]
  exact t.cut_mono (f.push_mono inf_le_left)

end Slice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
