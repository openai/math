module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Regular shapes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac

/-
 Compare Stock.StepSplit. No Stock or global family assumption.
-/
variable {H : Heart}

lemma Rich.mirror (h : Rich H) {X Y : H.C} (f : Mor X Y) :
    ∃ g, f ≫ₐ g ≫ₐ f = f := by
  obtain ⟨s,es⟩ := h.split _ f.factor_epic
  obtain ⟨t,et⟩ := h.split _ f.range.proj_epic
  have can : s ≫ₐ f = f.range.incl := calc
    _ = s ≫ₐ f.factor ≫ₐ f.range.incl := by rw [Mor.factor_incl]
    _ = _ := by rw [← Mor.seq_assoc, es, Mor.aid_seq]
  have z : (aid Y - f.range.proj ≫ₐ t) ≫ₐ f.range.proj = 0 := by rw [Mor.sub_seq,Mor.aid_seq,Mor.seq_assoc,et,Mor.seq_aid,sub_self]
  refine ⟨(f.range.short.exact.lift f.range.incl_monic _ z) ≫ₐ s, ?_⟩
  rw [Mor.seq_assoc, can, ExactA.lift_seq]
  have ez : f ≫ₐ f.range.proj = 0 := by rw [← Mor.range_le_ker_iff]; simp
  rw [Mor.seq_sub,Mor.seq_aid,← Mor.seq_assoc,ez,Mor.zero_seq,sub_zero]

lemma Rich.inc (h : Rich H) {X Y : H.C} (le : len H.C X ≤ len H.C Y) :
    ∃ f : Mor X Y, f.Monic := by
  obtain ⟨Z,e⟩ := h.attains _ (sub_nonneg.mpr le)
  obtain ⟨i⟩ := h.iso (X := bip X Z) (Y := Y) (by rw [Length.bip,e,add_sub_cancel])
  exact ⟨_,(bip.short_inl ..).monic.seq i.hom_monic⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
