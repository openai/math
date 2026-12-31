module

public import OAI.NumberTheory.Langlands.GradeSys.Patch
public import OAI.NumberTheory.Langlands.GradingBasic
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Linarith

/-!
# Assembly estimates

An assembly can miss some rank at the top (and the marker batch needn't have unit
weight). Directed gaps are controlled exactly.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

variable {X Y : GradeSys} {w v : PosReal}

namespace Hom

variable (H : X.Hom Y)

theorem rk_copy (x : X.win w) : rk (H.copy w x) = rk x := by
  rw [RankHom.rk_apply, H.scale, one_mul]

include H in
theorem mass_eq : X.mass = Y.mass := by
  rw [← X.rk_top 1, ← Y.rk_top 1, ← H.rk_copy, map_top]

theorem cum_copy (x : X.win w) (t : ℝ) :
    Y.cum (H.copy w x) t = X.cum x t := by
  rcases le_or_gt t 0 with h|h
  · simp [cum, X.pref_of_nonpos h, Y.pref_of_nonpos h]
  rcases le_total t w.val with h'|h'
  · let v : PosReal := ⟨t, h⟩
    change Y.cum _ v = X.cum _ v
    rw [← Y.len_layer_start h', ← X.len_layer_start h',
      H.layer_copy (Fits.start h'), H.rk_copy]
  · rw [cum, cum, Y.pref_of_ge h', X.pref_of_ge h',
      inf_top_eq, inf_top_eq, H.rk_copy]

theorem rk_inf_pref_copy (x : X.win w) (t : ℝ) :
    rk (H.copy w x ⊓ Y.pref w t) = rk (x ⊓ X.pref w t) :=
  mul_left_cancel₀ w.property.ne' (H.cum_copy x t)

@[simp] theorem copy_pref (w : PosReal) (t : ℝ) :
    H.copy w (X.pref w t) = Y.pref w t := by
  have hr := H.rk_inf_pref_copy (⊤ : X.win w) t
  rw [map_top, top_inf_eq, top_inf_eq] at hr
  have hi := H.rk_inf_pref_copy (X.pref w t) t
  rw [inf_idem, ← H.rk_copy] at hi
  apply eq_of_le_of_rk_ge
  · exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left hi.ge)
  · rw [H.rk_copy, hr]

end Hom

namespace Patch

open Combinatorics.Langlands

variable {H : X.Hom Y} {B : Shares} (P : Patch H B)

theorem mark_mono (g : B) (w : PosReal) : Monotone (P.mark g w) := by
  intro x y h
  rw [← sup_eq_right, ← P.mark_sup, sup_eq_right.mpr h]

@[simp] theorem mark_bot (g : B) (w : PosReal) : P.mark g w ⊥ = ⊥ :=
  bot_unique ((P.le_copy g w ⊥).trans (map_bot _).le)

variable (w)
variable (x y : B.Power (X.win w))

theorem mark_le_assemble (g : B) :
    P.mark g w (x g).val ≤ P.assemble w x :=
  le_iSup (fun g => P.mark g w (x g).val) g

@[simp] theorem assemble_bot : P.assemble w ⊥ = ⊥ := by
  simp [assemble]

theorem assemble_mono : Monotone (P.assemble w) :=
  fun _ _ h => iSup_mono (fun g => P.mark_mono g w (h g))

theorem assemble_sup :
    P.assemble w (x ⊔ y) = P.assemble w x ⊔ P.assemble w y := by
  apply le_antisymm _ (sup_le (P.assemble_mono w le_sup_left) (P.assemble_mono w le_sup_right))
  refine iSup_le (fun g => ?_)
  rw [Pi.sup_apply, Weight.val_sup, P.mark_sup]
  exact sup_le_sup (P.mark_le_assemble ..) (P.mark_le_assemble ..)

theorem assemble_diag_le (z : X.win w) :
    P.assemble w (B.vec (fun _ => z)) ≤ H.copy w z :=
  iSup_le (fun g => P.le_copy g w z)

theorem le_layer_assemble {a : ℝ} (h : Fits w a v) :
    P.assemble v (B.vec (fun g => X.layer a v (x g).val)) ≤
      Y.layer a v (P.assemble w x) :=
  iSup_le (fun g =>
    (P.le_layer_mark g h _).trans (Y.layer_mono h (P.mark_le_assemble ..)))

private theorem assemble_finsetSup :
    P.assemble w x = Finset.univ.sup (fun g => P.mark g w (x g).val) :=
  le_antisymm (iSup_le fun g => Finset.le_sup (f := fun g => P.mark g w (x g).val)
    (Finset.mem_univ g)) (Finset.sup_le (fun _ _ => P.mark_le_assemble ..))

theorem gap_assemble :
    gap (P.assemble w x) (P.assemble w y) ≤ gap x y := by
  rw [assemble_finsetSup, assemble_finsetSup, B.gap_power]
  exact (gap_sup ..).trans (Finset.sum_le_sum fun _ _ => P.gap_le ..)

theorem rdist_assemble :
    rdist (P.assemble w x) (P.assemble w y) ≤ rdist x y :=
  add_le_add (P.gap_assemble ..) (P.gap_assemble ..)

theorem rk_assemble_le : rk (P.assemble w x) ≤ rk x := by
  simpa [gap] using P.gap_assemble w x ⊥

theorem miss_nonneg : 0 ≤ P.miss w :=
  sub_nonneg.mpr ((rk_mono le_top).trans (Y.rk_top w).le)

theorem loss_assemble_le :
    rk x - rk (P.assemble w x) ≤ P.miss w + (B.total - 1) * X.mass := by
  have h := P.gap_assemble w ⊤ x
  rw [gap, gap, top_inf_eq,
    inf_eq_right.mpr (P.assemble_mono w le_top), B.rk_power ⊤] at h
  change _ ≤ B.avg (fun _ => rk (⊤ : X.win w)) - _ at h
  rw [B.avg_const, X.rk_top] at h
  rw [miss, ← H.mass_eq]
  linarith only [h]

end Patch

end OAI.NumberTheory.Langlands.GradeSys
