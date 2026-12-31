module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Weak isomorphisms for a Serre class

A weak isomorphism is an arrow whose kernel and cokernel are both null.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

variable {C : Ac} [Abel C] (S : Serre C) {X Y Z : C}

/-- Weak isomorphisms for a Serre class. -/
def Weak (f : Mor X Y) : Prop :=
  S.null f.ker.obj ∧ S.null f.range.quot

theorem of_monic {f : Mor X Y} (hf : f.Monic) (hY : S.null Y) : S.null X :=
  ((S.exact ⟨hf, f.exact_range, f.range.short.epic⟩).mp hY).1

theorem of_epic {f : Mor X Y} (hf : f.Epic) (hX : S.null X) : S.null Y :=
  ((S.exact ⟨f.ker.short.monic, f.exact_ker, hf⟩).mp hX).2

theorem iso (e : IsoA X Y) : S.null X ↔ S.null Y :=
  ⟨S.of_epic e.hom_epic, S.of_monic e.hom_monic⟩

theorem of_isZero (h : IsZeroA X) : S.null X :=
  (S.iso h.isoZero).mpr S.zero

theorem bip_iff : S.null (bip X Y) ↔ S.null X ∧ S.null Y :=
  S.exact (bip.short_inl X Y)

theorem of_exact {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g)
    (hX : S.null X) (hZ : S.null Z) : S.null Y :=
  (S.exact g.short_factor).mpr
    ⟨e.range ▸ S.of_epic f.factor_epic hX, S.of_monic g.range.short.monic hZ⟩

theorem ker_monic {f : Mor X Y} (hf : f.Monic) : S.null f.ker.obj := by
  apply S.of_isZero
  exact f.ker.short.monic.cancel.mp (by
    rw [Mor.aid_seq, Mor.zero_seq]; exact f.exact_ker.monic_iff.mp hf)

theorem quot_epic {f : Mor X Y} (hf : f.Epic) : S.null f.range.quot := by
  apply S.of_isZero
  exact f.range.short.epic.cancel.mp (by
    rw [Mor.seq_aid, Mor.seq_zero]; exact f.exact_range.epic_iff.mp hf)

theorem weak_isIso {f : Mor X Y} (hf : f.IsIso) : S.Weak f :=
  ⟨S.ker_monic hf.monic, S.quot_epic hf.epic⟩

theorem weak_of_null (f : Mor X Y) (hX : S.null X) (hY : S.null Y) : S.Weak f :=
  ⟨S.of_monic f.ker.short.monic hX, S.of_epic f.range.short.epic hY⟩

end OAI.NumberTheory.Langlands.Serre
