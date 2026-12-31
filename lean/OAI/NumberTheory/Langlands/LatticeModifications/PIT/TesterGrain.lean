module

import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Film
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Cost calculus for depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Film

variable (p : Film) {X Y Z : p.C}

theorem nonneg (X) : 0 ≤ p.ν X :=
  (len p.Short.C).nonneg _

theorem cost (X) :
    p.ν X = p.factor * (len p.C X - (len p.C).rk (p.depth X)) := by
  unfold ν
  rw [length]
  rw [← ((len p.C).sb_add_quot (p.depth X).range)]
  unfold Length.rk
  rw [add_sub_cancel_left]
  rfl

theorem cost_ker (X) : p.ν X = p.factor * (len p.C).sb (p.depth X).ker := by
  rw [cost, ← (len p.C).ker_add_rk (p.depth X), add_sub_cancel_right]

theorem cost_clear (h : p.Clear X) : p.ν X = p.factor * len p.C X := by
  unfold Clear at h; rw [cost, h, Length.rk_zero, sub_zero]

theorem epic {f : Mor X Y} (h : f.Epic) : p.ν Y ≤ p.ν X := by
  rw [cost,cost]
  apply mul_le_mul_of_nonneg_left _ p.pos.le
  have a := (len p.C).le_rk_seq_add (p.depth X) f
  rw [← natural, Length.rk_epic_seq _ h, Length.rk_epic _ h] at a
  linarith

theorem monic {f : Mor X Y} (h : f.Monic) : p.ν X ≤ p.ν Y := by
  rw [cost,cost]
  apply mul_le_mul_of_nonneg_left _ p.pos.le
  have a := (len p.C).le_rk_seq_add f (p.depth Y)
  rw [natural, Length.rk_seq_monic _ _ h, Length.rk_monic _ h] at a
  linarith

theorem iso (e : IsoA X Y) : p.ν X = p.ν Y :=
  le_antisymm (p.monic e.hom_monic) (p.epic e.hom_epic)

/-- Subadditivity on short exact sequences. -/
theorem subadd {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    p.ν Y ≤ p.ν X + p.ν Z := by
  have sub : (p.depth Y).ker ⊓ g.ker = f.push (p.depth X).ker := by
    have a : f.pull (p.depth Y).ker = (p.depth X).ker := by
      rw [← Mor.ker_seq, natural, Mor.ker_seq, h.monic.ker, Mor.pull_bot]
    rw [← a, Mor.push_pull, h.exact.range]
  have sup : g.push (p.depth Y).ker ≤ (p.depth Z).ker := by
    rw [Mor.push_le_iff, ← Mor.ker_seq, natural, Mor.ker_seq]
    exact Mor.ker_le_pull _ _
  rw [cost_ker,cost_ker,cost_ker,←mul_add]
  apply mul_le_mul_of_nonneg_left _ p.pos.le
  rw [← Length.sb_push_add _ g, sub, Length.sb_push_monic _ h.monic, add_comm]
  exact add_le_add le_rfl ((len p.C).sb_mono sup)

theorem exact {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) :
    p.ν Y ≤ p.ν X + p.ν Z := by
  refine (p.subadd g.short_factor).trans (add_le_add ?_ (p.monic g.range.incl_monic))
  rw [← h.range]; exact p.epic f.factor_epic

theorem ker (f : Mor X Y) :
    p.ν X ≤ p.ν f.ker.obj + p.ν Y :=
  p.exact f.exact_ker

theorem coker (f : Mor X Y) :
    p.ν Y ≤ p.ν X + p.ν f.range.quot :=
  p.exact f.exact_range

@[simp] theorem cost_zero : p.ν 0 = 0 := by
  rw [p.cost_clear p.clear.zero]
  simp

theorem isZero (h : IsZeroA X) : p.ν X = 0 := by
  rw [p.iso (h.iso (.zero _)), cost_zero]

theorem cost_bip (X Y) : p.ν (bip X Y) = p.ν X + p.ν Y := by
  have e : p.depth (bip X Y) = bip.map (p.depth X) (p.depth Y) := by
    apply bip.ext_out
    · rw [p.natural, bip.inl_map]
    · rw [p.natural, bip.inr_map]
  rw [cost,e,Length.bip,Length.rk_map,cost,cost,add_sub_add_comm,mul_add]

end Film

namespace Lamp

variable {B : Bench} (p : Lamp B) {X Y Z : p.C}

theorem ν_nonneg (X) : 0 ≤ p.ν X :=
  p.film.nonneg X

theorem ν_iso (e : IsoA X Y) : p.ν X = p.ν Y :=
  p.film.iso e

theorem ν_monic {f : Mor X Y} (h : f.Monic) : p.ν X ≤ p.ν Y :=
  p.film.monic h

theorem ν_epic {f : Mor X Y} (h : f.Epic) : p.ν Y ≤ p.ν X :=
  p.film.epic h

theorem ν_exact {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) :
    p.ν Y ≤ p.ν X + p.ν Z :=
  p.film.exact h

@[simp] theorem ν_zero : p.ν 0 = 0 :=
  p.film.cost_zero

theorem ν_bip (X Y) : p.ν (bip X Y) = p.ν X + p.ν Y :=
  p.film.cost_bip ..

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
