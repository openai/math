module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeGrade
public import OAI.NumberTheory.Langlands.SlabIntegral

/-!
# Slope law of a grade
-/

public section

namespace OAI.NumberTheory.Langlands

open Set MeasureTheory

theorem Slab.upper_sup (a b : EReal) : upper (a ⊔ b) = upper a ∩ upper b :=
  Set.ext fun x => show a ⊔ b ≤ x ↔ a ≤ x ∧ b ≤ x from sup_le_iff

theorem Score.geE_sup {L : Type*} [CompleteLattice L] (F : Score L) (a b : EReal) :
    F.geE (a ⊔ b) = F.geE a ⊓ F.geE b := F.geE_antitone.map_sup ..

namespace ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] (A : R.Bundle)

theorem slope_high (r : EReal) : (A.high r).slope = A.slope.restrict (Slab.upper r) := by
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_restrict_apply measurableSet_Ici, ← Slab.upper_coe, ← Slab.upper_sup,
    Score.law_upper, Score.geE_sup, ← Score.geE_coe]
  rw [hn_high, Sb.rk_eq, Sb.rk_eq, Length.sb_pull, range_map_highι,
    (((A.high r).monic_map_iff A _).mpr (A.satMono_highι r).monic).ker,
    Length.sb_bot, add_zero]

theorem slope_grade (s : Slab) : (A.grade s).slope = A.slope.restrict s.bin := by
  have h (u v : Set ℝ) : u \ (u ∩ v) = u \ v := by ext; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [s.bin_eq_sdiff, sdiff_eq_compl_inter, ← Measure.restrict_restrict
    (Slab.measurableSet_upper _).compl, ← slope_high]
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_restrict_apply measurableSet_Ici, ← Slab.upper_coe,
    ← Score.geE_coe, hn_grade,
    ← sdiff_eq, ← h,
    ← Slab.upper_sup, measureReal_sdiff (Slab.upper_antitone le_sup_left)
      (Slab.measurableSet_upper _),
    Score.law_upper, Score.law_upper, Score.geE_sup, sub_eq_iff_eq_add]
  rw [← ker_map_gradeπ]
  exact (Length.sb_push_add (len _) _ _).symm

theorem rank_grade' (s : Slab) : (A.grade s).rank = A.slope.real s.bin := by
  rw [A.rank_grade, Score.law_bin]

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
