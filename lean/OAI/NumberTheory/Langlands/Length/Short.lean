module

public import OAI.NumberTheory.Langlands.Length.H

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Prefix lengths and short exact sequences

The middle object's prefix length is at most the sum for the endpoints.
The difference measures failure of exactness of each of the truncation and
shortening functors.

For all this, assume balancedness in the dual cases involving annihilators.
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)
variable {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}

theorem h_exact_T (H : ExactA f g) (hg : g.Epic) (t : ℝ) :
    ℓ.h Y t = ℓ.rk (Tmap t f) + ℓ.h Z t := by
  have := ℓ.rk_add (Tmap_exact t H hg)
  rw [ℓ.rk_epic (Tmap_epic t hg)] at this
  exact this.symm

theorem h_exact_K [ℓ.Balanced] (H : ExactA f g) (hf : f.Monic) (t : ℝ) :
    ℓ.h Y t = ℓ.h X t + ℓ.rk (Kmap t g) := by
  rw [← ℓ.sb_K, ← ℓ.sb_K]
  have := ℓ.rk_add (Kmap_exact t H hf)
  rw [ℓ.rk_monic (Kmap_monic t hf)] at this
  exact this.symm

theorem h_short_le (H : ShortExactA f g) (t : ℝ) :
    ℓ.h Y t ≤ ℓ.h X t + ℓ.h Z t := by
  rw [ℓ.h_exact_T H.exact H.epic]
  exact add_le_add_left (ℓ.rk_le_src _) _

theorem h_exact_le [ℓ.Balanced] (H : ExactA f g) (t : ℝ) :
    ℓ.h Y t ≤ ℓ.h X t + ℓ.h Z t := by
  have H' : ExactA f g.factor :=
    ExactA.iff_range.mpr (by rw [H.range, ← g.range.incl_monic.ker_seq, g.factor_incl])
  rw [ℓ.h_exact_T H' g.factor_epic]
  exact add_le_add (ℓ.rk_le_src _) (ℓ.h_sub _ _)

theorem rk_Tmap (f : Mor X Y) (t : ℝ) :
    ℓ.rk (Tmap t f) = ℓ X - ℓ.sb (f.pull (D t Y)) := by
  rw [← ℓ.rk_epic_seq (D t X).proj_epic, proj_Tmap, eq_sub_iff_add_eq']
  simpa only [Mor.ker_seq, Sb.ker_proj] using ℓ.ker_add_rk (f ≫ₐ (D t Y).proj)

theorem rk_Kmap (f : Mor X Y) (t : ℝ) :
    ℓ.rk (Kmap t f) = ℓ.sb (f.push (K t X)) := by
  rw [← ℓ.rk_seq_monic _ (K t Y).incl_monic, Kmap_incl, rk_incl_seq]

namespace Faithful

variable {ℓ} (hf : ℓ.Faithful)

include hf

theorem short_Tmap_iff (H : ShortExactA f g) (t : ℝ) :
    ShortExactA (Tmap t f) (Tmap t g) ↔ ℓ.h Y t = ℓ.h X t + ℓ.h Z t := by
  refine ⟨ℓ.add, ?_⟩
  rw [ℓ.h_exact_T H.exact H.epic]
  exact fun h => ⟨hf.monic_of_rk (add_right_cancel h),
    Tmap_exact _ H.exact H.epic, Tmap_epic _ H.epic⟩

theorem short_Kmap_iff [ℓ.Balanced] (H : ShortExactA f g) (t : ℝ) :
    ShortExactA (Kmap t f) (Kmap t g) ↔ ℓ.h Y t = ℓ.h X t + ℓ.h Z t := by
  constructor
  · rw [← ℓ.sb_K, ← ℓ.sb_K, ← ℓ.sb_K]
    exact ℓ.add
  · rw [ℓ.h_exact_K H.exact H.monic, ← ℓ.sb_K Z]
    exact fun h => ⟨Kmap_monic _ H.monic, Kmap_exact _ H.exact H.monic,
      hf.epic_of_rk (add_left_cancel h)⟩

omit [Depths C] in
private theorem short_iff_aux (mf : f.Monic) (eg : g.Epic) (z : f ≫ₐ g = 0) :
    ShortExactA f g ↔ ℓ Y = ℓ X + ℓ Z := by
  refine ⟨ℓ.add, fun h => ⟨mf, hf.exact_of_rk_add z ?_, eg⟩⟩
  rw [ℓ.rk_monic mf, ℓ.rk_epic eg, h]

theorem short_Dmap_iff (H : ShortExactA f g) (t : ℝ) :
    ShortExactA (Dmap t f) (Dmap t g) ↔ ℓ.h Y t = ℓ.h X t + ℓ.h Z t := by
  have z : Dmap t f ≫ₐ Dmap t g = 0 := by
    rw [← Dmap_seq, H.exact.seq_eq_zero]
    exact (Dfun t).map_zero X Z
  rw [short_iff_aux hf (Dmap_monic _ H.monic) (Dmap_epic _ H.epic) z]
  change ℓ.sb (D t Y) = ℓ.sb (D t X) + ℓ.sb (D t Z) ↔ _
  rw [sb_D, sb_D, sb_D, ℓ.add H, ← add_sub_add_comm, sub_right_inj]

theorem short_DKmap_iff [ℓ.Balanced] (H : ShortExactA f g) (t : ℝ) :
    ShortExactA (DKmap t f) (DKmap t g) ↔ ℓ.h Y t = ℓ.h X t + ℓ.h Z t := by
  have z : DKmap t f ≫ₐ DKmap t g = 0 := by
    rw [← DKmap_seq, H.exact.seq_eq_zero]
    exact (DKfun t).map_zero X Z
  rw [short_iff_aux hf (DKmap_monic _ H.monic) (DKmap_epic _ H.epic) z]
  rw [len_DK, len_DK, len_DK, ℓ.add H, ← add_sub_add_comm, sub_right_inj]

end Faithful

end OAI.NumberTheory.Langlands.Length
