module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Iridescent

/-!
# Packet valuation at a slit

Width-d cuts place in width e, compatibly with packet operations.
Damage comparison via mixed-width depth profiles in `../../Reach`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Depths PIT
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0, 0}]
variable {d e : {x : ℝ // 0 < x}} (h : d ≤ e)
variable {X Y : A.armor.B.N}

private abbrev arrow (f : A.armor.B.Arr X Y) :
    A.W.Mat (A.R.stored.orig X) (A.R.stored.orig Y) := f

private theorem normalized_rank (f : A.armor.B.Arr X Y) :
    (len _).sb ((A.armor.lamp d).eye.map f).range =
      A.W.crk d (arrow A f) / d := by
  refine (Aperture.sb_eq _).trans ?_
  rw [(Aperture.exact A.C d).sub_range]
  rfl

private theorem wire (Z : A.armor.B.N) :
    len _ ((A.armor.lamp d).eye.eval Z) = A.W.rank (A.R.stored.orig Z) :=
  A.W.aperture_len _ _

include h

private theorem ker (f : A.armor.B.Arr X Y) :
    (A.armor.lamp d).ν ((A.armor.lamp d).eye.map f).ker.obj =
      (len A.C).h (A.W.coeff (arrow A f) e).ker.obj d / d := by
  rw [Armor.lamp_ν, A.W.h_ker _ h, max_eq_left d.property.le, sub_div,
      mul_div_cancel_left₀ _ d.property.ne', ← wire A (d := d), ← normalized_rank]
  exact eq_sub_of_add_eq ((len _).ker_add_rk _)

private theorem coker (f : A.armor.B.Arr X Y) :
    (A.armor.lamp d).ν ((A.armor.lamp d).eye.map f).range.quot =
      (len A.C).h (A.W.coeff (arrow A f) e).range.quot d / d := by
  rw [Armor.lamp_ν, A.W.h_coker _ h, max_eq_left d.property.le, sub_div,
      mul_div_cancel_left₀ _ d.property.ne', ← wire A (d := d), ← normalized_rank]
  exact eq_sub_of_add_eq' ((len _).sb_add_quot _)

omit [QLinear A.C] [Wires.ExtensionKit] in
private theorem bounds (Z : A.C) :
    (len A.C).h Z e / e ≤ (len A.C).h Z d / d ∧
      (len A.C).h Z d / d ≤ (e : ℝ) / d * ((len A.C).h Z e / e) := by
  constructor
  · have := A.W.balanced
    simpa only [Length.sec, Length.h_zero, sub_zero] using
      (len A.C).sec_anti_right Z le_rfl d.property h
  · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ e.property.ne']
    exact div_le_div_of_nonneg_right ((len A.C).h_mono Z h) d.property.le

omit h [Wires.ExtensionKit] in
private theorem defect_eq {C : Ac.{0}} [Abel C] [Measured C] {Z : C}
    (S T : Sb Z) : len _ (S.defect T) = gap S T := by
  rw [Sb.gap_eq_rk, Length.rk, Mor.range_seq, Sb.range_incl]
  rfl

/-- Slit d places in width e, with constant e/d. -/
@[expose] noncomputable def placement [A.Central] :
    Placement ((e : ℝ) / d) (A.armor.lamp d) (A.armor.lamp e) where
  cut := A.wind h
  scalar := A.scalar e ((e : ℝ) - d)
  whole X := (A.wind_top h X).symm
  compat X Y := (A.scalar_wr_eval ..).symm
  full g := by exact TokensMS.iridescent _ _ g.supply
  narrow := A.armor.lamp_ν d
  wide := A.armor.lamp_ν e
  kernel f := by
    rw [ker A h, ker A le_rfl]
    exact bounds A h _
  cokernel f := by
    rw [coker A h, coker A le_rfl]
    exact bounds A h _
  defect S T := by
    erw [Armor.lamp_ν, Armor.lamp_ν, defect_eq, defect_eq, wind_gap, ← mul_assoc,
      div_mul_div_cancel₀ d.property.ne', div_self e.property.ne', one_mul]
  push f S := by
    unfold Cloud.wind
    erw [(A.broaden_exact h).sub_push, ← Mor.seq_push, thread_natural, Mor.seq_push]
    rfl
  wr U Z := by
    obtain ⟨f, rfl⟩ := (A.armor.rich d).range U
    have d_ok := (A.armor.lamp_good d).bright
    have e_ok := (A.armor.lamp_good e).bright
    erw [d_ok.wr_range_map, wind_active_range, wind_active_range,
      e_ok.wr_push, e_ok.wr_range_map, A.scalar_wr_eval]
    rfl
  join {_ J} _ U := by
    classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Finset.sup_empty, Cloud.wind, AF.sub_bot, Mor.push_bot]
    | @insert j s _ ih => erw [Finset.sup_insert, Finset.sup_insert, wind_sup, ih]

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket
