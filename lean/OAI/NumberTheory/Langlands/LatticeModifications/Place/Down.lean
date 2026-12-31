module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
public import OAI.NumberTheory.Langlands.FlatPort
public import OAI.NumberTheory.Langlands.ThroughOp
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Issuing predication at nested widths

The coupons issue compatible, flat predicates on all active sockets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac
open Depths

section
universe u
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

structure Rail (W : Wires N C) (X : N) where
  cut {w : ℝ} (hw : 0 < w) : Sb (W.eval w X)
  down {d w} (hd : 0 < d) (le : d ≤ w) :
    (W.down le X).push (cut (hd.trans_le le)) = cut hd
  up {d w} (hd : 0 < d) (le : d ≤ w) :
    (W.up le X).pull (cut (hd.trans_le le)) = cut hd
  a : ℝ
  rank {w} (hw : 0 < w) : (len C).sb (cut hw) = w * a

namespace Rail
variable {W : Wires N C} {X : N} (r : Rail W X) {d w : ℝ}

theorem h (hw : 0 < w) (hd : 0 < d) (le : d ≤ w) :
    (len C).h (r.cut hw).obj d = d * r.a := by
  let := W.balanced
  rw [← Length.Balanced.sb_K]

  rw [← (len C).sb_push_monic (r.cut hw).incl_monic,
    ← pull_K d (r.cut hw).incl_monic, Mor.push_pull, Sb.range_incl]
  rw [← r.rank hd, ← (len C).sb_push_monic (W.up_monic le X),
    ← r.up hd le, Mor.push_pull, W.up_range]
  rw [inf_comm]

theorem flat (hw : 0 < w) : (len C).Flat w (r.cut hw).obj := by
  have k := (W.killed_eval w X).sub (r.cut hw)
  refine ⟨k,r.a, fun d => ?_⟩
  rcases le_or_gt d 0 with h|h
  · rw [Length.h_nonpos _ h, max_eq_right (min_le_of_left_le h), zero_mul]
  rcases le_total d w with l|l
  · rw [min_eq_left l, max_eq_left h.le, r.h hw h l]
  rw [Length.h_killed _ (k.mono l), min_eq_right l, max_eq_left hw.le]
  exact r.rank hw

variable [Abel C.op]

lemma op_up (W : Wires N C) (le : d ≤ w) (X : N) :
    W.op.up le X.op = (W.down le X).op := by
  apply (W.op.down_epic le X.op).cancel.mp
  rw [W.op.down_up]
  exact congrArg Mor.op (W.down_up le X).symm

def op : Rail W.op X.op where
  cut hw := (r.cut hw).op
  down hd le := (Sb.op_pull ..).symm.trans (congrArg Sb.op (r.up hd le))
  up hd le := by
    rw [op_up]
    exact (Sb.op_push ..).symm.trans (congrArg Sb.op (r.down hd le))
  a := W.rank X - r.a
  rank hw := by
    change (len C.op).sb (r.cut hw).op = _
    rw [len_sb_op, r.rank, W.len_eval, max_eq_left hw.le, mul_sub]

end Rail
end

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} {d : Podium B}

namespace Issuer

open CategoryTheory.Langlands

variable (t : Issuer d) {X : B.N}

def rail (p : t.sys.pred X) : Rail d.A.W (d.emb X) where
  cut hw := (t.issue hw).sp p
  down hd le := by
    apply ((d.R.door.down_push hd le (t.pair _ p)).eq (t.pair hd p)).mpr
    exact genRed_down _ _
  up hd le := by
    apply ((d.R.door.up_pull hd le (t.pair _ p)).eq (t.pair hd p)).mpr
    exact genRed_up _ _
  a := rk p
  rank hw := by
    have e := (t.issue hw).rk_sp p
    change (len d.A.C).sb _ / _ = _ at e
    exact ((div_eq_iff hw.ne').mp e).trans (mul_comm ..)

variable {w : ℝ} (hw : 0 < w)

lemma free (p : t.sys.pred X) :
    d.A.R.SupportsSb ⊥ ((t.rail p).cut hw) :=
  (t.pair hw p).free

lemma flat (p : t.sys.pred X) :
    ((d.A.R.port hw).sys.pull d.emb).Flat ((t.issue hw).sp p) := by
  have e := d.A.R.flat_port hw _ (t.free hw p) ((t.rail p).flat hw)
  intro Y q
  rw [WireSys.pull_rect]
  exact ((d.A.R.port hw).sys.rk_map_hom _ _).trans (e q)

end Issuer

end OAI.NumberTheory.Langlands.LatticeModifications.Place

