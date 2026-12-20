module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Broadcast

/-!
# Sections of multiplexed cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Cutting

variable (u : Cutting) (C D : u.Channel)

def fieldCut : u.sq.Sections :=
  fun w => (u.band w).link.cold.cut (C.mix _)

def sideCut (s : u.sq.menu) : (u.sq.slot s).obj.Cut :=
  (u.tile s).cold.cut (C.mix _)

private theorem level_st : HasSt C.level (sts C.level) :=
  has_sts (by trop [C.level_nonneg,C.level_le])

theorem len_fieldCut (w) :
    len (u.fieldCut C w) = max w 0 * sts C.level := by
  have h := (u.band w).link.cold.st_len (C.mix _)
  rw [C.dim_mix (u.band w).width, show u.z.G.res (screen w) = _ from u.z.G.res_std (max w 0)] at h
  exact h.unique ((HasSt.ofReal _ _).mul (u.level_st C))

theorem len_sideCut (s) :
    len (u.sideCut C s) = s.val.width * sts C.level := by
  have h := (u.tile s).cold.st_len (C.mix _)
  rw [C.dim_mix (u.lip_live s).mu,
    show u.z.G.res (lip s).mu = u.z.G.ofReal s.val.width by rw [Play.lip_mu,Scale.res_std]] at h
  exact h.unique ((HasSt.ofReal _ _).mul (u.level_st C))

theorem len_field_inf :
    len (u.fieldCut C 1 ⊓ u.fieldCut D 1) =
      sts (ravg fun i => (C.crop 1 i ⊓ D.crop 1 i).dim) := by
  have h := (u.band 1).link.cold.st_len (C.mix _ ⊓ D.mix _)
  rw [RC.Cold.Link.cut_inf,C.dim_mix_inf D (u.band 1).width] at h
  rw [← show screen 1 = 1 by unfold screen; standardize; simp]
  exact h.sts_eq.symm

theorem eval_fieldCut (s w) :
    (u.sq.ev s w).map (u.fieldCut C w) ≤ u.sideCut C s := by
  have h := (u.tile s).cold.cut_mono (C.eval_mix (u.lip_live s) (u.band w).width)
  rw [(u.band w).link.cold.cut_image] at h
  exact h

theorem vert_sideCut {A} (h : C.Wave D A) (s) :
    ((u.sq.slot s).vert A).map (u.sideCut C s) ≤ u.sideCut D s := by
  have k := (u.tile s).cold.cut_mono (h (u.lip_live s))
  rw [(u.tile s).cold.cut_image, ← u.playX_lift] at k
  exact k

theorem deg_fieldCut (w) : (u.sq.V w).deg (u.fieldCut C w) = 0 :=
  (u.band w).link.neutral (fun U => .of_le (u.z.sec_upper U))
    (.of_le (neg_nonpos.mp ((u.z.sec_lower _).trans_eq (C.ht_mix (u.band w).width))))

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
