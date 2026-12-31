module

public import OAI.NumberTheory.Langlands.LMSMixed
public import Mathlib.Data.Set.Finite.Basic

/-!
# Support decomposition for mixed hull

The finite grade support of each object. Peeling off any given grade with
its complement; thus induction by separable sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}

def grades (X : C) : Set (Rows.Grade C) :=
  {g | ∃ A : Row C, A.grade = g ∧ ∃ f : Mor A.obj X, f ≠ 0}

theorem no_in (h : A.grade ∉ grades X) (f : Mor A.obj X) : f = 0 := by
  by_contra hf; exact h ⟨A, rfl, f, hf⟩

theorem grades_zero (h : IsZeroA X) : grades X = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, f, hf⟩ => hf (h.eq_to f)

theorem grades_bip (X Y : C) : grades (bip X Y) = grades X ∪ grades Y := by
  ext g
  rw [Set.mem_union]
  constructor
  · rintro ⟨A, rfl, f, hf⟩
    contrapose! hf
    apply bip.ext_in
    · simp [no_in hf.1]
    · simp [no_in hf.2]
  · rintro (⟨A, rfl, f, hf⟩ | ⟨A, rfl, f, hf⟩)
    · exact ⟨A, rfl, f ≫ₐ bip.inl,
        fun h => hf (by simpa using congrArg (· ≫ₐ bip.fst) h)⟩
    · exact ⟨A, rfl, f ≫ₐ bip.inr,
        fun h => hf (by simpa using congrArg (· ≫ₐ bip.snd) h)⟩

theorem grades_iso (e : IsoA X Y) : grades X = grades Y := by
  have h {U V : C} (i : IsoA U V) : grades U ⊆ grades V := by
    rintro _ ⟨A, rfl, f, hf⟩
    exact ⟨A, rfl, f ≫ₐ i.hom, fun h => hf (by simpa using congrArg (· ≫ₐ i.inv) h)⟩
  exact (h e).antisymm (h e.symm)

variable [Rows.Mixable C]

theorem grades_row (A : Row C) : grades A.obj = {A.grade} := by
  ext
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, rfl, f, h⟩
    by_contra k
    exact h (Rows.Mixable.orthog (A := B) (B := A) k _)
  · rintro rfl
    exact ⟨A, rfl, aid _, A.not_isZero⟩

theorem finite_grades (X : C) : (grades X).Finite := by
  induction Rows.Mixable.span X with
  | zero h => simp [grades_zero h]
  | row A => simp [grades_row]
  | bip _ _ h k => rw [grades_bip]; exact h.union k
  | iso _ e ih => rwa [← grades_iso e]

def supp (X : C) : Finset (Rows.Grade C) :=
  (finite_grades X).toFinset

theorem mem_supp : g ∈ supp X ↔ g ∈ grades X := Set.Finite.mem_toFinset _

theorem supp_zero (h : IsZeroA X) : supp X = ∅ := by
  ext; simp [mem_supp, grades_zero h]

@[simp] theorem supp_row (A : Row C) : supp A.obj = {A.grade} := by
  ext; simp [mem_supp, grades_row]

theorem mem_supp_bip : g ∈ supp (bip X Y) ↔ g ∈ supp X ∨ g ∈ supp Y := by
  simp [mem_supp, grades_bip]

theorem supp_iso (e : IsoA X Y) : supp X = supp Y := by
  ext; simp [mem_supp, grades_iso e]

theorem vanish_in (h : A.grade ∉ supp X) (f : Mor A.obj X) : f = 0 :=
  no_in (h <| mem_supp.mpr ·) f

/-- Test vanishing on pure sources. -/
theorem test_in (f : Mor X Y)
    (h : ∀ A : Row C, ∀ g : Mor A.obj X, g ≫ₐ f = 0) : f = 0 := by
  induction Rows.Mixable.span X with
  | zero k => exact k.eq_from f
  | row A => simpa using h A (aid _)
  | bip _ _ hx hy =>
    apply bip.ext_out
    · rw [Mor.seq_zero]; exact hx _ fun A g => by rw [← Mor.seq_assoc]; exact h A _
    · rw [Mor.seq_zero]; exact hy _ fun A g => by rw [← Mor.seq_assoc]; exact h A _
  | iso _ e ih =>
    have l : e.hom ≫ₐ f = 0 := ih _ fun A g => by rw [← Mor.seq_assoc]; exact h A _
    simpa using congrArg (e.inv ≫ₐ ·) l

theorem vanish_out (h : A.grade ∉ supp X) (f : Mor X A.obj) : f = 0 := by
  apply test_in
  intro B k
  by_cases he : B.Same A
  · rw [← he.grade_eq] at h
    rw [vanish_in h k]; simp
  · exact Rows.Mixable.orthog he _

theorem supp_nonempty (h : ¬ IsZeroA X) : (supp X).Nonempty := by
  contrapose! h
  refine test_in _ fun A k => ?_
  rw [vanish_in (A := A) (by simp [h]) k]; simp

def drop (X : C) (hy : IsZeroA Y) : IsoA (bip X Y) X :=
  ⟨bip.fst, bip.inl, by
    apply bip.ext_in
    · simp
    · exact (hy.eq_to _).trans (hy.eq_to _).symm, by simp⟩

private def exchange (X Y Z T : C) :
    IsoA (bip (bip X Y) (bip Z T)) (bip (bip X Z) (bip Y T)) :=
  (bip.assoc ..).trans ((bip.iso (.refl _) <|
    (bip.assoc ..).symm.trans <|
      (bip.iso (bip.swap ..) (.refl _)).trans (bip.assoc ..)).trans (bip.assoc ..).symm)

theorem peel (h : g ∈ supp X) :
    ∃ (A : Row C) (Y : C), A.grade = g ∧ g ∉ supp Y ∧ Nonempty (IsoA (bip A.obj Y) X) := by
  induction Rows.Mixable.span X with
  | zero hx => simp [supp_zero hx] at h
  | row A =>
    simp only [supp_row, Finset.mem_singleton] at h
    exact ⟨A, 0, h.symm, by simp [supp_zero (IsZeroA.zero C)], ⟨drop _ (.zero _)⟩⟩
  | iso _ e ih =>
    rw [← supp_iso e] at h
    obtain ⟨A, Y, he, hy, ⟨f⟩⟩ := ih h
    exact ⟨A, Y, he, hy, ⟨f.trans e⟩⟩
  | @bip X Y _ _ ix iy =>
    rw [mem_supp_bip] at h
    by_cases hx : g ∈ supp X
    · obtain ⟨A, U, ha, hu, ⟨i⟩⟩ := ix hx
      by_cases hy : g ∈ supp Y
      · obtain ⟨B, V, hb, hv, ⟨j⟩⟩ := iy hy
        have k : A.Same B := ha.trans hb.symm
        exact ⟨k.sum, bip U V, ha, by simp [mem_supp_bip, hu, hv],
          ⟨(exchange ..).trans (bip.iso i j)⟩⟩
      · exact ⟨A, bip U Y, ha, by simp [mem_supp_bip, hu, hy],
          ⟨(bip.assoc ..).symm.trans (bip.iso i (.refl _))⟩⟩
    · obtain ⟨B, V, hb, hv, ⟨j⟩⟩ := iy (h.resolve_left hx)
      exact ⟨B, bip V X, hb, by simp [mem_supp_bip, hv, hx],
        ⟨(bip.assoc ..).symm.trans ((bip.iso j (.refl _)).trans (bip.swap ..))⟩⟩

def Sep (X Y : C) : Prop := Disjoint (supp X) (supp Y)

theorem sep_iff : Sep X Y ↔ ∀ g ∈ supp X, g ∉ supp Y :=
  Finset.disjoint_left.trans (by simp)

@[elab_as_elim]
theorem inductWrite {P : C → Prop}
    (zero : ∀ X, IsZeroA X → P X)
    (row : ∀ A : Row C, P A.obj)
    (add : ∀ X Y, Sep X Y → P X → P Y → P (bip X Y))
    (iso : ∀ X Y, IsoA X Y → P X → P Y) (X : C) : P X := by
  induction n : (supp X).card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hx : IsZeroA X
    · exact zero X hx
    obtain ⟨g, hg⟩ := supp_nonempty hx
    obtain ⟨A, Y, ha, hy, ⟨e⟩⟩ := peel hg
    have hlt : supp Y ⊂ supp X :=
      ⟨fun _ k => by rw [← supp_iso e]; exact mem_supp_bip.mpr (.inr k), fun k => hy (k hg)⟩
    exact iso _ _ e (add _ _ (by simp [sep_iff, ha, hy]) (row A)
      (ih _ ((Finset.card_lt_card hlt).trans_eq n) Y rfl))

def addMul (X Y Z : C) : IsoA (bip X Y ⊗ₒ Z) (bip (X ⊗ₒ Z) (Y ⊗ₒ Z)) :=
  (tRight Z).bipIso X Y

def mulAdd (X Y Z : C) : IsoA (X ⊗ₒ bip Y Z) (bip (X ⊗ₒ Y) (X ⊗ₒ Z)) :=
  (tLeft X).bipIso Y Z

theorem mem_supp_row_tensor (h : g ∈ supp (A.obj ⊗ₒ X)) :
    ∃ t ∈ supp X, A.grade * t = g := by
  induction Rows.Mixable.span X with
  | zero hx =>
    have hz : IsZeroA (A.obj ⊗ₒ _) := (tLeft _).map_isZero hx
    simp [supp_zero hz] at h
  | row B =>
    rw [← Row.obj_mul, supp_row, Finset.mem_singleton] at h
    exact ⟨B.grade, by simp, h.symm⟩
  | bip _ _ hx hy =>
    rw [supp_iso (mulAdd ..), mem_supp_bip] at h
    rcases h with h | h
    · obtain ⟨_, k, hg⟩ := hx h; exact ⟨_, mem_supp_bip.mpr (.inl k), hg⟩
    · obtain ⟨_, k, hg⟩ := hy h; exact ⟨_, mem_supp_bip.mpr (.inr k), hg⟩
  | iso _ e ih =>
    rw [← supp_iso ((IsoA.refl A.obj).tensor e)] at h
    rw [← supp_iso e]; exact ih h

theorem Sep.tensor [IsLeftCancelMul (Rows.Grade C)] (h : Sep X Y) (A : Row C) :
    Sep (A.obj ⊗ₒ X) (A.obj ⊗ₒ Y) := by
  apply sep_iff.mpr
  intro g hx hy
  obtain ⟨s, hs, rfl⟩ := mem_supp_row_tensor hx
  obtain ⟨t, ht, he⟩ := mem_supp_row_tensor hy
  exact sep_iff.mp h s hs (mul_left_cancel he ▸ ht)

end OAI.NumberTheory.Langlands.LMS.Mix
