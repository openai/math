module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.TailTensorBasic
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Window comparison lemmas -/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

variable {d : ℝ} {X Y Z : C}

theorem Depths.Killed.star_left (hx : Killed d X) (Y : C) : Killed d (Y ⋆ₒ X) := by
  rw [killed_iff_tau, tau_star, killed_iff_tau.mp hx]
  exact (sLeft Y).map_zero X X

theorem winComp_assoc_inv (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    ((tAssoc X Y Z).inv ≫ₐ winComp d (X ⊗ₒ Y) Z) ≫ₐ winComp d X Y ▷ₛ Z =
    (winComp d X (Y ⊗ₒ Z) ≫ₐ X ◁ₛ winComp d Y Z) ≫ₐ (sAssoc X Y Z).inv := by
  rw [Mor.seq_assoc, winComp_nat (hy.tensor_left _) hz (hy.star_left _) hz,
    winComp_nat hx (hz.tensor_left _) hx (hz.star_left _)]
  apply (sAssoc X Y Z).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [winComp_assoc hx hy hz, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

theorem winComp_braid_inv (hx : Killed d X) (hy : Killed d Y) :
    (tBraid X Y).inv ≫ₐ winComp d X Y = winComp d Y X ≫ₐ (sBraid X Y).inv := by
  have e : (sBraid X Y).inv = (sBraid Y X).hom := @tBraid_inv C StarTensor.alt X Y
  rw [tBraid_inv, e, winComp_braid hy hx]

theorem evlen_star (e : Eval C) (X Y : C) :
    evlen e (X ⋆ₒ Y) = evlen e (X ⊗ₒ Y) := by
  obtain ⟨t,h⟩ := LocalCore.torsion Y
  have hy := killed_iff_tau.mpr h
  rw [← (evlen e).integral_profile_total (hy.star_left X),
      ← (evlen e).integral_profile_total (hy.tensor_left X)]
  simp only [profile_star, profile_tensor]

theorem len_star (X Y : C) : len C (X ⋆ₒ Y) = len C (X ⊗ₒ Y) := by
  rw [← integral_evlen, ← integral_evlen]
  simp only [evlen_star]

theorem evrk_winComp_win (e : Eval C) (A : FB C) (hy : Killed d Y) :
    (evlen e).rk (winComp d (win d A) Y) = evlen e (win d A ⊗ₒ Y) := by
  rcases le_or_gt d 0 with hd|hd
  · refine le_antisymm ((evlen e).rk_le_src _) ?_
    rw [← (evlen e).h_killed (hy.tensor_left _), (evlen e).h_nonpos hd]
    exact (evlen e).nonneg _
  rw [Length.rk, winComp_image e hd.le (killed_win d A) hy, evlen_win_tensor e A hy,
    ← (evlen e).h_killed hy, ← (evlen e).integral_profile_zero Y hd.le,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le hd.le] at ht
  rw [Length.profile_win, ite_eq_left (max_lt (sub_lt_self d ht.1) hd)]

theorem isIso_winComp_win (A : FB C) (hy : Killed d Y) :
    (winComp d (win d A) Y).IsIso := by
  rw [(len_faithful C).isIso_iff, len_star, and_self]
  let x := (winComp d (win d A) Y).range.obj
  change len C x = _
  rw [← integral_evlen, ← integral_evlen]
  congr 1
  funext e
  exact evrk_winComp_win e A hy

theorem isIso_winComp_win_right (hx : Killed d X) (B : FB C) :
    (winComp d X (win d B)).IsIso := by
  rw [← Mor.seq_aid (winComp ..), ← (sBraid X (win d B)).hom_inv, ← Mor.seq_assoc,
    winComp_braid hx (killed_win _ _)]
  exact (((tBraid ..).trans (isIso_winComp_win B hx).iso).trans
    (sBraid _ _).symm).hom_isIso

end OAI.NumberTheory.Langlands
