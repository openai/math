module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.FunctorStrict
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Toolkit: horizontal cuts viewed vertically -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}

variable (s : Seat F) {X Y : W}

def ci : TI (s.wire.seq s.i) (F.seq R.objT) :=
  (s.iso.post R.objT).copyEnds (s.wire.seq_assoc ..) rfl

def gi : TI (s.wire.seq s.g) (F.seq R.genT) :=
  (s.iso.post R.genT).copyEnds (s.wire.seq_assoc ..) rfl

@[simp] theorem ci_app (X) : s.ci.app X = s.ciso X := rfl
@[simp] theorem gi_app (X) : s.gi.app X = s.giso X := rfl

theorem fiber_i_sub {U : s.H} (x : Sb U) :
    (s.emb.bundle U).fiber (s.i.sub x) = s.g.sub x :=
  (s.emb.bundle x.obj).fiber_range (s.emb.bundle U) _

theorem fiber_sub (x : Sb (s.wire X)) :
    (F.bundle X).fiber (s.sub x) = s.cut x := by
  rw [sub, cut, (s.emb.bundle _).fiber_push, s.fiber_i_sub]
  rfl

namespace Good

variable {s} (hs : s.Good)
include hs

theorem scales_wire [Abel W] [Measured W] (h : (F.seq R.genT).Scales 1) :
    s.wire.Scales 1 :=
  (h.of_iso s.gi.symm.toAI).of_seq_one hs.scales

theorem neutral_wire (X : W) : (F.bundle X).Neutral :=
  (hs.neutral (s.wire X)).of_iso (s.ciso X).symm

theorem rk_i (U : s.H) : R.rk (s.i U) = len s.H U :=
  (s.emb.bundle U).rank_eq_rk.symm.trans (hs.scales.len_eq U)

theorem rk_cut (x : Sb (s.wire X)) : rk (s.cut x) = rk x :=
  ((len R.G).sb_push_monic (s.giso X).hom_monic _).trans (hs.scales.sb_eq x)

theorem rk_sub (x : Sb (s.wire X)) : R.rk (s.sub x).obj = rk x := by
  rw [← (F.bundle X).rank_fiber, s.fiber_sub]
  exact hs.rk_cut x

theorem cut_le {x y : Sb (s.wire X)} : s.cut x ≤ s.cut y ↔ x ≤ y := by
  rw [cut, cut, (s.giso X).hom_monic.push_le_push, hs.scales.faithful_one.sub_le_sub]

theorem sub_le {x y : Sb (s.wire X)} : s.sub x ≤ s.sub y ↔ x ≤ y := by
  rw [sub, sub, (s.ciso X).hom_monic.push_le_push, hs.faithful.sub_le_sub]

theorem deg_i_sub {U : s.H} (x : Sb U) : R.deg (s.i.sub x).obj = 0 :=
  (hs.neutral x.obj).obj.range (hs.neutral U).obj (s.i.map x.incl) |>.deg

omit hs in
private theorem clear_of_deg {A : R.Bundle} (hn : A.Neutral) {x : Sb A.obj}
    (hx : R.deg x.obj = 0) :
    A.Clear (A.fiber x) ∧ A.sat (A.fiber x) = x := by
  have h := A.deg_le_d_fiber x
  rw [hx, EReal.coe_zero] at h
  refine ⟨(hn.nonpos _).antisymm h, (Bundle.eq_sat_of_d_le rfl ?_).symm⟩
  rw [hx, EReal.coe_zero]
  exact hn.nonpos _

theorem clear_g_sub {U : s.H} (x : Sb U) : (s.emb.bundle U).Clear (s.g.sub x) :=
  s.fiber_i_sub x ▸ (clear_of_deg (hs.neutral _) (hs.deg_i_sub x)).1

theorem sat_g_sub {U : s.H} (x : Sb U) : (s.emb.bundle U).sat (s.g.sub x) = s.i.sub x :=
  s.fiber_i_sub x ▸ (clear_of_deg (hs.neutral _) (hs.deg_i_sub x)).2

theorem deg_sub (x : Sb (s.wire X)) : R.deg (s.sub x).obj = 0 :=
  (R.deg_push_of_monic (s.ciso X).hom_monic _).trans (hs.deg_i_sub x)

theorem clear_cut (x : Sb (s.wire X)) : (F.bundle X).Clear (s.cut x) :=
  s.fiber_sub x ▸ (clear_of_deg (hs.neutral_wire _) (hs.deg_sub x)).1

theorem sat_cut (x : Sb (s.wire X)) : (F.bundle X).sat (s.cut x) = s.sub x :=
  s.fiber_sub x ▸ (clear_of_deg (hs.neutral_wire _) (hs.deg_sub x)).2

theorem exists_i_sub {U : s.H} {x : Sb (s.i U)} (hx : R.deg x.obj = 0) :
    ∃ y, s.i.sub y = x := by
  have h := clear_of_deg (hs.neutral U) hx
  obtain ⟨y, hy⟩ := hs.closed _ h.1
  exact ⟨y, by rw [← hs.sat_g_sub, hy]; exact h.2⟩

theorem exists_sub {x : Sb (F.bundle X).obj} (hx : R.deg x.obj = 0) :
    ∃ y, s.sub y = x := by
  obtain ⟨y, hy⟩ := hs.exists_i_sub
    ((R.deg_push_of_monic (s.ciso X).inv_monic _).trans hx)
  exact ⟨y, by rw [sub, hy, ← Mor.seq_push]; simp⟩

theorem exists_cut {x : (F.bundle X).Cut} (hx : (F.bundle X).Clear x) :
    ∃ y, s.cut y = x := by
  have h : (F.bundle X).Rational x := Bundle.d_ne_bot.mp (by
    rw [hx, ← EReal.coe_zero]; exact (EReal.bot_lt_coe 0).ne')
  have e : R.deg ((F.bundle X).sat x).obj = 0 :=
    EReal.coe_injective (h.d_eq.symm.trans (hx.trans EReal.coe_zero.symm))
  obtain ⟨y, hy⟩ := hs.exists_sub e
  exact ⟨y, by rw [← s.fiber_sub, hy, h.fiber_sat]⟩

theorem exists_unique_cut {x : (F.bundle X).Cut} (hx : (F.bundle X).Clear x) :
    ∃! y, s.cut y = x := by
  obtain ⟨y, rfl⟩ := hs.exists_cut hx
  exact ⟨y, rfl, fun z (hz : s.cut z = _) =>
    (hs.cut_le.mp hz.le).antisymm (hs.cut_le.mp hz.ge)⟩

theorem cut_push (f : Mor X Y) (x : Sb (s.wire X)) :
    s.cut ((s.wire.map f).push x) = ((F.seq R.genT).map f).push (s.cut x) := by
  have h := s.gi.natural f
  rw [s.gi_app, s.gi_app] at h
  rw [cut, cut, hs.scales.exact.sub_push, ← Mor.seq_push, ← Mor.seq_push, ← h]
  rfl

theorem sub_push (f : Mor X Y) (x : Sb (s.wire X)) :
    s.sub ((s.wire.map f).push x) = ((F.seq R.objT).map f).push (s.sub x) := by
  have h := s.ci.natural f
  rw [s.ci_app, s.ci_app] at h
  rw [sub, sub, hs.exact.sub_push, ← Mor.seq_push, ← Mor.seq_push, ← h]
  rfl

end Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
