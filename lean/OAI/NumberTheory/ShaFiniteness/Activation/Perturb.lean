module

public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI
public import OAI.NumberTheory.ShaFiniteness.Arch.Pass
import OAI.NumberTheory.ShaFiniteness.Arch.TileGap

/-!
# Metric perturbation by rank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

variable {C : Stage} {X Y : C.Obj}

lemma Stage.Obj.Hom.gap_map_sub (f g : X ⟶ₒ Y) (U) :
    gap (f.map U) (g.map U) ≤ len (f-g).range := by
  have h := Hom.gap_add_map (f-g) g U (g.map U)
  rw [sub_add_cancel, gap_self, add_zero] at h
  refine h.trans ?_
  rw [gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono (Hom.map_le_range ..))

lemma dist_sq_warp_le_rank [C.Full] [FlagTheory.{1}]
    {a b : ℝ} (hab : a ≤ b) {x : F X.Cut} (hx : InCap a b x)
    {f g : X ⟶ₒ X} (hf : Bijective f) (hg : Bijective g) :
    dist (warp f x) (warp g x) ^ 2 ≤ 2 * (b-a) ^ 2 * len (f-g).range := by
  refine (Arch.dist_sq_of_leakage (ε := len (f-g).range)
    hab (hx.warp f) (hx.warp g) (by simp) (le_refl 0) ?_).trans_eq (by ring)
  intro t
  rw [sub_zero, cut_warp hf, cut_warp hg]
  exact Hom.gap_map_sub ..

end OAI.NumberTheory.ShaFiniteness
