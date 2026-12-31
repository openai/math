module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Block rank detects composition -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open bip

variable {B : Ac} [Abel B] [Measured B] {X Y Z W : B}

theorem rk_desc_monic_iff {f : Mor X Z} (hf : f.Monic) (g : Mor Y Z) :
    (len B).rk (desc f g) = len B X ↔ ∃ u, u ≫ₐ f = g := by
  rw [← (len B).rk_monic hf]
  have h : f.range ≤ (desc f g).range := by
    simpa using Mor.range_seq_le inl (desc f g)
  constructor
  · intro he
    apply hf.exists_lift
    rw [(len_faithful B).sb_eq h he.symm]
    simpa using Mor.range_seq_le inr (desc f g)
  · rintro ⟨u, rfl⟩
    refine le_antisymm ?_ ((len B).rk_le_of_range_le h)
    simpa [desc_seq] using (len B).rk_seq_le_right (desc (aid _) u) f

theorem schur_iff (e : IsoA Y W) (g : Mor Y Z) (f : Mor X W) (h : Mor X Z) :
    (len B).rk (desc (lift e.hom g) (lift f h)) = len B Y ↔ f ≫ₐ e.inv ≫ₐ g = h := by

  have hm : (lift e.hom g).Monic :=
    Mor.Monic.of_seq (g := fst) (by rw [lift_fst]; exact e.hom_monic)
  rw [rk_desc_monic_iff hm]
  constructor
  · rintro ⟨u, hu⟩
    have a := congrArg (· ≫ₐ fst) hu
    have b := congrArg (· ≫ₐ snd) hu
    simp only [Mor.seq_assoc, lift_fst, lift_snd] at a b
    rw [← a]; simpa using b
  · intro hh
    exact ⟨f ≫ₐ e.inv, ext_in (by simp) (by simp [hh])⟩

theorem schur_id_iff (g : Mor Y Z) (f : Mor X Y) (h : Mor X Z) :
    (len B).rk (desc (lift (aid _) g) (lift f h)) = len B Y ↔ f ≫ₐ g = h := by
  simpa [IsoA.refl] using schur_iff (.refl _) g f h

end OAI.NumberTheory.Langlands.Law

