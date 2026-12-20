module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square
public import OAI.NumberTheory.ShaFiniteness.Initial.Spanning

/-!
# Digit alignment

Bridge the tape digit to the exact DigitPage cutter via agreement
on both pieces of the splice (which also span on the hot side).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


variable {u : Cutting}

namespace Strip.Align
variable {x y} {X : Strip u x} {Y : Strip u y} (i : X.Align Y)

abbrev warm (v) := X.B.hot Y.B i.hom v

theorem spec (v) : X.B.Spec Y.B i.hom v (i.warm v) := i.integral.specialize v

theorem onto (v) (a) (ha : a ∈ Y.B.base v) : ∃ b ∈ X.B.base v, i.warm v b = a :=
  ⟨_, (i.flip.spec v).sends ha, ((i.spec v).sync.rightInverse (i.flip.spec v).sync
      i.iso.apply_symm_apply) a⟩

theorem eye (s v a) : Y.ey s v (i.warm v a) = X.ey s v a := by
  have t := (Y.sync s 0 v).comp (i.spec v).sync
  rw [show (Y.ev s).comp i.hom = X.ev s from Stage.Obj.Hom.ext (i.eval s)] at t
  exact DFunLike.congr_fun (t.unique (X.sync s 0 v)) a

end Strip.Align

namespace Splice
variable {v : FinPlace u.d.K} {d n w} (s : Splice u v.1 d n w)

abbrev cut : s.Z.B.loc v ⟶ₜ s.X.B.loc v :=
  (s.Z.link.hot v).map (s.X.link.hot v) (u.z.cut (std v.1) s.z s.x)

theorem cut_pre : s.cut.comp (s.X.vy s.Z 1 v) = (s.X.B.loc v).id := by
  rw [cut, Strip.vy, ← RC.Heat.Link.map_comp,
      u.z.cut_vy (u.has v.1) s.X.width s.Z.width s.le,
      RC.Heat.Link.map_id]

theorem cut_hop : s.cut.comp ((u.band n).vy s.Z s.mat v) = 0 := by
  rw [cut, Strip.vy, ← RC.Heat.Link.map_comp, mat,
      u.z.cut_shift_zero (u.has v.1) (u.band n).width s.Z.width (.of_le s.sum_le)
        s.X.width (.of_le s.fare.ge), RC.Heat.Link.map_zero]

variable (T : Tape u.sq) [T.Valid]

-- Give the cold and hot composites a single sync witness
abbrev gate : s.Z.B.obj ⟶ₒ (u.band d).B.obj :=
  (T.digit v.1 d w).comp s.full.hom

abbrev glow : s.Z.B.loc v ⟶ₜ (u.band d).B.loc v :=
  (u.sq.hotDigit T v d w).comp (s.full.warm v)

theorem gate_sync :
    s.Z.B.Sync (u.band d).B (s.gate T) v (s.glow T) := by
  have h : (u.band w).B.Integral (u.band d).B (T.digit v.1 d w) := T.digit_integral ..
  exact (h.specialize v).sync.comp (s.full.spec v).sync

theorem gate_pre : (s.gate T).comp s.pre = s.left.hom := by
  have h := T.digit_prefix v.1 d s.d_le
  rw [T.digit_self] at h
  ext a
  change T.digit v.1 d w (s.full.hom (s.pre a)) = _
  rw [s.pre_sq]
  exact DFunLike.congr_fun h _

theorem gate_hop : (s.gate T).comp s.hop = 0 := by
  have h := T.digit_ker v.1 s.d0 w
  rw [show w-d = n by rw [← s.total, add_sub_cancel_left]] at h
  ext a
  change T.digit v.1 d w (s.full.hom (s.hop a)) = 0
  rw [s.hop_sq, ← Stage.Obj.Hom.mem_ker, h]
  exact Stage.Obj.Hom.mem_range.mpr ⟨a,rfl⟩

theorem digit (c) :
    u.sq.hotDigit T v d w (s.full.warm v c) = s.left.warm v (s.cut c) := by
  have hp := s.X.exact_sync s.Z s.pass1 v
  have hq := (u.band n).exact_sync s.Z s.pass2 v
  have p : (s.glow T).comp (s.X.vy s.Z 1 v) = s.left.warm v := by
    have k := (s.gate_sync T).comp hp
    rw [show s.X.vx s.Z 1 = s.pre from rfl, s.gate_pre] at k
    exact k.unique (s.left.spec v).sync
  have q : (s.glow T).comp ((u.band n).vy s.Z s.mat v) = 0 := by
    have k := (s.gate_sync T).comp hq
    rw [show (u.band n).vx s.Z s.mat = s.hop from rfl, s.gate_hop] at k
    exact k.unique (WC.Bundle.spec_zero ..).sync
  change s.glow T c = _
  obtain ⟨a,b,rfl⟩ := WC.Bundle.spanning s.X.semistable (u.band n).semistable s.Z.semistable
    s.pre_track.integral s.hop_track.integral hp hq s.bijective c
  rw [map_add, map_add s.cut]
  simp only [← Tower.Hom.comp_apply (f := s.X.vy s.Z 1 v),
    ← Tower.Hom.comp_apply (f := (u.band n).vy s.Z s.mat v),
    s.cut_pre, s.cut_hop,p,q]
  simp

end OAI.NumberTheory.ShaFiniteness.Init.Splice
