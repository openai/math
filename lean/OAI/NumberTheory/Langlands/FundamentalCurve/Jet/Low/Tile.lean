module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Interpolates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.LowMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Transfer from slot grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {u v : ℝ}

local notation:max "S" => l.slots
local notation:max "F" => flag l i f v

namespace Desk

variable (d : Desk l i f)
include d

local notation:max "g" => Bundle.map (l.slots.slot v f) (l.slots.slot v a) (l.slots.res v f a)

theorem flag_eq (k : l.slots.GOK v a f) : F a = (g).ker := by
  have h := d.slots.valid
  have box := k.le.trans d.box
  have e := h.boxMap_epic i k.right d.box
  have ker : l.slotK i v a = ((t.S i v).map (l.slots.slot v f) (l.boxMap i v f)).pull (g).ker := by
    rw [← Mor.ker_seq, Bundle.map_seq_map, h.boxMap_res i k d.box,
      ← Bundle.fiber_ker, h.boxMap_ker i k.left box]
    exact ((show l.SlotOK v a from k.left).regular i v).fiber_sat.symm
  rw [flag, ker, (Bundle.epic_map _ _ e).push_pull]

end Desk

structure Tile (l : t.Label G) (i : Box L) (f a b : Profile G) : Prop extends Desk l i f where
  pair (v : ℝ) : l.slots.GOK v a b
  le : b ≤ f

namespace Tile

variable (s : Tile l i f a b)
include s

local notation:max "g" => Bundle.map (l.slots.slot v b) (l.slots.slot v a) (l.slots.res v b a)
variable {k c : ℝ}

theorem grade_iff :
    LowStrike ((S).slot v b) ⊥ (g).ker k c ↔ Floor ((S).grade v a b) k c := by
  have h := s.slots.valid.inc_short (s.pair v)
  rw [← Bundle.fiber_ker, ← h.exact.range, Bundle.fiber_range ((S).grade v a b)]
  exact LowStrike.range_iff (Bundle.satMono_of_short _ _ _ h)

theorem low (r : Floor ((S).grade v a b) k c) :
    LowStrike ((S).slot v f) (F b) (F a) k c := by
  have k' : (S).GOK v b f := ⟨(s.pair v).right, s.fits _, s.le⟩
  rw [s.flag_eq k', s.flag_eq ((s.pair v).trans k'),
    ← s.slots.valid.res_trans (s.pair v) k', ← Bundle.map_seq_map (B := (S).slot v b),
    Mor.ker_seq]
  exact (s.grade_iff.mpr r).pull (Bundle.rational_ker ..) (s.slots.valid.res_epic k')


variable [Ambient R]
local notation:max "K" => l.kernel v
local notation:max "ev" x:arg => Bundle.map (t.T v) (l.slots.slot v x) (l.eval v x)

theorem of_kernel (h : l.Interpolates)
    (q : Profile G) (qa : q ⊓ b = a) (broad : (q ⊔ b).mass < v)
    (rq : (t.T v).Rational (K q)) (low : LowStrike (t.T v) ⊥ (K q) k c) :
    Floor ((S).grade v a b) k c := by
  have j := s.pair v
  have hw := ((q ⊔ b).mass_nonneg.trans broad.le)
  have slot := s.slots.valid
  have key {x} (hx : l.SlotOK v x) : (ev x).ker = K x := by
    rw [← Bundle.fiber_ker, slot.eval_ker hx hw]
    exact (hx.regular.kernel_rat s.valid s.tvalid hw).fiber_sat
  have epi := slot.eval_epic j.right ((Profile.mass_le_mass le_sup_right).trans_lt broad)
  have e : (g).ker = (ev b).push (K q) := by
    conv => lhs; rw [← (Bundle.epic_map _ _ epi).push_pull (g).ker, ← Mor.ker_seq,
      Bundle.map_seq_map, slot.eval_res j hw, key j.left]
    have k := (h.interp s.tvalid broad.le).kernel_inf s.valid s.tvalid hw
    rw [qa] at k
    rw [k, Mor.push_sup, ← key j.right, Mor.push_ker, sup_bot_eq]
  apply s.grade_iff.mp
  rw [e]
  exact low.push rq _ _

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
