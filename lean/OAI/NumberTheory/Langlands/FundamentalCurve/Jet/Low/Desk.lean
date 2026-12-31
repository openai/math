module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Basic setup for the sandwich inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {v : ℝ} {C : R.Bundle}

local notation:max "S" => l.slots.slot v f
local notation:max "T" => C.tensor (l.slots.slot v f)
local notation:max "F" => flag l i f v
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "gr" => grade l i f v C
local notation:max "cy" => cyl l i f v C
local notation:max "dom" => Steps l f

structure Desk (l : t.Label G) (i : Box L) (f : Profile G) : Prop where
  tvalid : t.Valid
  valid : l.Valid
  separation : l.Separation
  slots : l.HasSlots
  ok : l.SlotOK 0 f
  box : f ≤ i.profile

namespace Desk

variable (d : Desk l i f)
include d

theorem fits (v) : l.SlotOK v f :=
  ⟨d.ok.toFirm, .inr ⟨_, d.box⟩⟩

theorem domf : dom f := ⟨d.ok.regular, le_rfl⟩

theorem positive : 0 < t.mult := d.tvalid.mult_pos


theorem rank (v) : (l.slots.slot v f).rank = t.mult * f.mass :=
  d.slots.valid.rank (d.fits v)

local notation:max "π" => Bundle.map (t.S i v) (l.slots.slot v f) (l.boxMap i v f)
local notation:max "K" => l.slotK i v

theorem ker : (π).ker = K f := by
  rw [← Bundle.fiber_ker, d.slots.valid.boxMap_ker i (d.fits v) d.box,
    (d.ok.regular i v).fiber_sat]

theorem end_flag : F f = ⊥ := by rw [flag, ← d.ker, Mor.push_ker]

omit d in
theorem rat (ha : dom a) : (S).Rational (F a) := Bundle.Rational.push (ha.1 _ _) _ _

variable [Ambient R]

theorem dom0 : dom 0 := ⟨d.valid.regular_zero d.tvalid, bot_le⟩

theorem splits : Profile.Splits dom :=
  (d.separation.splits d.tvalid d.valid).restrict _ (fun _ _ _ _ h _ => h.trans)

theorem anti : Antitone (F) := fun _ _ h =>
  Mor.push_mono _ ((d.valid.slot_laws d.tvalid i v).anti h)

theorem rank_flag (ha : dom a) : rk (F a) = t.mult * (f.mass - a.mass) := by
  have e := (π).gap_gc (K a) ⊥
  have k := d.valid.slot_laws d.tvalid i v
  rw [Mor.pull_bot, d.ker, gap, gap, inf_bot_eq, Sb.rk_bot, sub_zero,
    inf_eq_right.mpr (k.anti ha.2)] at e
  have u := k.rank f
  have v := k.rank a
  rw [inf_eq_left.mpr d.box] at u
  rw [inf_eq_left.mpr (ha.2.trans d.box)] at v
  rw [flag,e]; linarith


theorem start_flag : F 0 = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [d.rank_flag d.dom0, Sb.rk_top]
  change (S).rank ≤ _
  rw [d.rank, Profile.mass_zero, sub_zero]

theorem span (ha : dom a) (hb : dom b) (ab : a ≤ b) :
    rk (F a) - rk (F b) = t.mult * (b-a).mass := by
  rw [d.rank_flag ha, d.rank_flag hb, Profile.mass_sub_of_le ab]
  ring

end Desk

structure Test (l : t.Label G) (i : Box L) (f : Profile G) (v : ℝ)
    (C : R.Bundle) (X : (C.tensor (l.slots.slot v f)).Cut)
    (Y Z : TimeGroup G → C.Cut) (h : ℝ) : Prop extends Desk l i f where
  nonneg : 0 ≤ h
  rank_bound : ∀ z ∈ tsupport f, rk (Z z) ≤ h
  small : Sandwich l i f v C X Y Z

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
