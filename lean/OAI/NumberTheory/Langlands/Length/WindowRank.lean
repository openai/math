module

import Mathlib.Topology.Order.MonotoneConvergence

public import OAI.NumberTheory.Langlands.Length.WinLength
public import OAI.NumberTheory.Langlands.Length.Sec
public import Mathlib.Topology.Instances.Real.Lemmas
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Ranks across widths

For an integral arrow f let r(d) be its image length on width d.
Then r(d)/d increases. Limits both at zero and infinity exist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open CategoryTheory.Langlands
open scoped Ac Topology
open Filter Set

variable {C : Ac} [Abel C] [TauDepth C] (ℓ : Length C ℝ)

theorem rk_seq_tau {X Y : C} (f : Mor X Y) (t : ℝ) :
    ℓ.rk (f ≫ₐ tau t Y) = ℓ.rk f - ℓ.h f.range.obj t := by
  conv_lhs => rw [← f.factor_incl]
  rw [Mor.seq_assoc, ℓ.rk_epic_seq f.factor_epic, ← tau_nat,
    ℓ.rk_seq_monic _ f.range.incl_monic,rk,TauDepth.tau_range,sb_D]; rfl

variable {A B : FB C} (f : Mor A B)

theorem h_win_range {a b : ℝ} (e : a ≤ b) :
    ℓ.h ((win b).map f).range.obj (b - a) =
      ℓ.rk ((win b).map f) - ℓ.rk ((win a).map f) := by
  rw [eq_sub_iff_add_eq,add_comm, ← eq_sub_iff_add_eq, ← ℓ.rk_seq_tau, ← down_up B e, ← Mor.seq_assoc,
    ℓ.rk_seq_monic _ (monic_up B e)]
  rw [← down_nat]
  exact (ℓ.rk_epic_seq (epic_down A e) _).symm

theorem rk_win_le (d : ℝ) :
    ℓ.rk ((win d).map f) ≤ max d 0 * ℓ (win 1 A) := by
  rw [← win_eq]
  exact ℓ.rk_le_src _

theorem rk_win_nonpos {d : ℝ} (hd : d ≤ 0) :
    ℓ.rk ((win d).map f) = 0 :=
  le_antisymm (by simpa [max_eq_right hd] using ℓ.rk_win_le f d) (ℓ.rk_nonneg _)

def wr (d : ℝ) : ℝ := ℓ.rk ((win d).map f) / d

theorem wr_nonneg (d : ℝ) : 0 ≤ ℓ.wr f d := by
  rcases le_total d 0 with e | e
  · simp [wr,ℓ.rk_win_nonpos f e]
  · exact div_nonneg (ℓ.rk_nonneg _) e

theorem mono_wr : Monotone (ℓ.wr f) := by
  let := ℓ.balanced_of_tau
  intro a b e
  rcases le_or_gt a 0 with k|k
  · rw [wr,ℓ.rk_win_nonpos f k,zero_div]
    exact ℓ.wr_nonneg f b
  have z := ℓ.h_win_range f (k.le.trans e)
  rw [sub_zero, ℓ.rk_win_nonpos f le_rfl,sub_zero] at z
  have m := ℓ.sec_anti_left ((win b).map f).range.obj le_rfl (sub_nonneg.mpr e)
    (sub_lt_self b k)
  simpa only [wr,sec,h_zero,z,ℓ.h_win_range f e,sub_sub_cancel,sub_zero] using m

theorem wr_le (d : ℝ) : ℓ.wr f d ≤ ℓ (win 1 A) := by
  rcases le_or_gt d 0 with k|k
  · rw [wr,ℓ.rk_win_nonpos f k,zero_div]
    exact ℓ.nonneg _
  · rw [wr,div_le_iff₀ k,mul_comm]
    simpa only [max_eq_left k.le] using ℓ.rk_win_le f d

def winTop : ℝ := ⨆ d, ℓ.wr f d

def winZero : ℝ := sInf (ℓ.wr f '' Ioi 0)

theorem tendsto_winTop :
    Tendsto (fun d ↦ ℓ.rk ((win d).map f) / d) atTop (𝓝 (ℓ.winTop f)) :=
  tendsto_atTop_ciSup (ℓ.mono_wr f) ⟨_, by rintro _ ⟨d,rfl⟩; exact ℓ.wr_le f d⟩

theorem tendsto_winZero :
    Tendsto (fun d ↦ ℓ.rk ((win d).map f) / d) (𝓝[>] 0) (𝓝 (ℓ.winZero f)) :=
  (ℓ.mono_wr f).tendsto_nhdsGT _

end OAI.NumberTheory.Langlands.Length
