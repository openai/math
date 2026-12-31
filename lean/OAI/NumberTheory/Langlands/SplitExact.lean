module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.Mor.Regular
import OAI.NumberTheory.Langlands.SbFactor

/-!
Split short exact sequences survive any additive functor.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} [Abel C] [Abel D] {X Y Z : C} {i : Mor X Y} {p : Mor Y Z}

theorem ShortExactA.left_of_right_split (h : ShortExactA i p) (s : Mor Z Y) (hs : s ≫ₐ p = aid Z) :
    ∃ r : Mor Y X, i ≫ₐ r = aid X ∧ (r ≫ₐ i) + (p ≫ₐ s) = aid Y := by
  have e : (aid Y - (p ≫ₐ s)) ≫ₐ p = 0 := by
    rw [Mor.sub_seq, Mor.aid_seq, Mor.seq_assoc, hs, Mor.seq_aid, sub_self]
  refine ⟨h.exact.lift h.monic _ e, h.monic.cancel.mp ?_, ?_⟩
  · rw [Mor.seq_assoc, ExactA.lift_seq, Mor.seq_sub, ← Mor.seq_assoc, h.exact.seq_eq_zero,
      Mor.zero_seq, sub_zero, Mor.seq_aid, Mor.aid_seq]
  · rw [ExactA.lift_seq, sub_add_cancel]

theorem ShortExactA.of_split (ip : i ≫ₐ p = 0)
    (s : Mor Z Y) (hs : s ≫ₐ p = aid Z) (r : Mor Y X) (hr : i ≫ₐ r = aid X)
    (e : (r ≫ₐ i) + (p ≫ₐ s) = aid Y) : ShortExactA i p where
  monic _ _ h := by simpa only [← Mor.seq_apply, hr, Mor.aid_apply] using congrArg r h
  exact y := by
    constructor
    · intro hy
      exact ⟨r y, by simpa [hy] using Mor.congr e y⟩
    · rintro ⟨x, rfl⟩
      rw [← Mor.seq_apply, ip, Mor.zero_apply]
  epic z := ⟨s z, by rw [← Mor.seq_apply, hs, Mor.aid_apply]⟩

theorem ShortExactA.map_of_split (h : ShortExactA i p) (hs : p.SplitEpi) (F : AF C D) :
    ShortExactA (F.map i) (F.map p) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨r,hr,e⟩ := h.left_of_right_split s hs
  refine .of_split ?_ (F.map s) ?_ (F.map r) ?_ ?_
  · rw [← F.map_seq, h.exact.seq_eq_zero, F.map_zero]
  · rw [← F.map_seq, hs, F.map_aid]
  · rw [← F.map_seq, hr, F.map_aid]
  · rw [← F.map_seq, ← F.map_seq, ← F.map_add, e, F.map_aid]

theorem AF.exact_of_all_epi_split (F : AF C D)
    (h : ∀ {Y Z : C} (p : Mor Y Z), p.Epic → p.SplitEpi) : F.Exact :=
  fun _ _ _ _ p e => e.map_of_split (h p e.epic) F

end OAI.NumberTheory.Langlands
