module
public import OAI.NumberTheory.ShaFiniteness.Initial.Lens
public import OAI.NumberTheory.ShaFiniteness.Initial.Shell
public import OAI.NumberTheory.ShaFiniteness.Initial.Joint

/-!
# The initial square properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


namespace Cutting
variable (u : Cutting) {s t : Stamp}

theorem res_scene (h : t ≤ s) (X : u.sq.Sections) :
    (u.res s t).map (u.sq.scene X (u.seat s)) = u.sq.scene X (u.seat t) := by
  change (u.res s t).map (⨆ w, ((u.band w).ev s).map (X w)) =
    ⨆ w, ((u.band w).ev t).map (X w)
  erw [Stage.Obj.Hom.map_iSup]
  refine iSup_congr fun w => ?_
  erw [← Stage.Obj.Hom.comp_map, (u.band w).res_ev h]
  rfl

theorem res_branch (h : t ≤ s) (σ) (X) :
    (u.res s t).map ((u.tile s).board.branch σ X) =
      (u.tile t).board.branch σ ((u.res s t).map X) := by
  have e : (u.res s t).comp ((u.tile s).board.pr {σ}) =
      ((u.tile t).board.pr {σ}).comp (u.res s t) :=
    u.res_act h (u.d.rat_proj _)
  unfold BAction.branch
  erw [← Stage.Obj.Hom.comp_map, e, Stage.Obj.Hom.comp_map]
  rfl

theorem screening : u.sq.Show where
  all _ := trivial
  shell := u.shell
  radial X σ r l k s := by
    let Y t := (u.tile t).board.branch σ (u.sq.scene X (u.seat t))
    have g := u.radial Y r (fun t => k (u.seat t)) (fun t => l (u.seat t))
      (by intro _ _ h; apply le_of_eq; unfold Y; erw [u.res_branch h, u.res_scene h]) s
    exact ⟨k s, g.eq⟩
  upper := ⟨6 * factor u.κ, mul_pos (by norm_num) u.factor_pos, fun s w =>
    (u.upper s w).trans_eq (by unfold ceiling; ring)⟩
  lens v s t ha hb ht w _ a h := by
    rw [u.eval_hot, u.eval_hot]
    exact (u.band w).lens v s t ha hb ht h
  joint s h _ hw := u.joint (fun i => (s i).val) h hw

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
