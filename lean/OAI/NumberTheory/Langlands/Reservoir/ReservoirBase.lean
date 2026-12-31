module
public import OAI.NumberTheory.Langlands.Depths.Aperture.ApertureWide
public import OAI.NumberTheory.Langlands.Reservoir
public import OAI.NumberTheory.Langlands.UFrame.RankedRelay

/-! The reservoir comparison with lengths normalized. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir

open Depths
open scoped Ac

abbrev Width := {x : ℝ // 0 < x}

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)

/-- Family of fixed-width hearts. -/
abbrev ap (i : I) := Aperture (P i).C w

/-- Step category data. -/
abbrev pool := U.ranked (ap P w)

/-- Renormalize step. -/
abbrev fill : AF (U.tank P w).cat (pool U P w).cat :=
  U.relay _ (fun _ ↦ Aperture.normalize_scales _ _)

abbrev drain : AF (pool U P w).cat (U.tank P w).cat :=
  U.relay _ (fun _ ↦ Aperture.expand_scales _ _)


theorem fill_drain : (fill U P w).seq (drain U P w) = AF.id _ := by
  refine Eq.trans ?_ (U.relay_id (fun _ ↦ AF.scales_id _))
  exact U.relay_seq _ (fun i ↦ Aperture.normalize_scales (P i).C w)
    _ (fun i ↦ Aperture.expand_scales (P i).C w) (fun _ ↦ AF.scales_id _)

theorem drain_fill : (drain U P w).seq (fill U P w) = AF.id _ := by
  refine Eq.trans ?_ (U.relay_id (fun _ ↦ AF.scales_id _))
  exact U.relay_seq _ (fun i ↦ Aperture.expand_scales (P i).C w)
    _ (fun i ↦ Aperture.normalize_scales (P i).C w) (fun _ ↦ AF.scales_id _)

theorem fill_scales : (fill U P w).Scales (w : ℝ)⁻¹ :=
  U.relay_scales _ _

theorem fill_equiv : (fill U P w).IsEquiv :=
  .of_inverse (.ofEq (fill_drain U P w).symm) (.ofEq (drain_fill ..))

theorem drain_equiv : (drain U P w).IsEquiv :=
  .of_inverse (.ofEq (drain_fill U P w).symm) (.ofEq (fill_drain ..))

abbrev poolWide {w v} (h : w ≤ v) : AF (pool U P w).cat (pool U P v).cat :=
  U.relay _ (fun i ↦ Aperture.widen_scales (P i).C h)


private theorem wide_drain_incl {w v} (h : w ≤ v) :
    (poolWide U P h).seq ((drain U P v).seq (U.tankIncl P v)) =
      (drain U P w).seq (U.tankIncl P w) := by
  refine (pool U P w).fun_ext (fun _ ↦ rfl) ?_
  intro X Y f
  simp only [AF.seq_map, poolWide, drain]
  erw [U.relay_map, U.relay_map, U.tankIncl_map, U.relay_map, U.tankIncl_map]
  rfl

variable [Brew]

/-- Fixed-width heart on brewed side. -/
abbrev basin := Aperture (U.brew P).C w

abbrev basinWide {w v} (h : w ≤ v) : AF (basin U P w) (basin U P v) :=
  Aperture.widen h

/-- Compare hearts. -/
abbrev stream : AF (basin U P w) (pool U P w).cat :=
  (U.pump P w).seq (fill U P w)

theorem stream_full : (stream U P w).Full :=
  (U.pump_sat P w).full.seq (fill_equiv U P w).full

theorem stream_faithful : (stream U P w).Faithful :=
  (U.pump_sat P w).faithful.seq (fill_equiv U P w).faithful

theorem stream_scales : (stream U P w).Scales 1 := by
  refine ⟨(U.pump_sat P w).exact.seq (fill_scales U P w).exact,
    fun X ↦ ?_, zero_le_one⟩
  change len _ (fill U P w (U.pump P w X)) = _
  erw [one_mul, (fill_scales ..).len_mul, U.pump_len, ← div_eq_inv_mul]
  exact (Aperture.normalize_len _ w X).symm


private theorem dry :
    Nonempty (AI ((stream U P w).seq ((drain U P w).seq (U.tankIncl P w)))
      (Aperture.incl.seq (U.jarIncl P))) := by
  change Nonempty (AI ((U.pump P w).seq (((fill U P w).seq (drain U P w)).seq
    (U.tankIncl P w))) (Win.incl.seq (U.jarIncl P)))
  rw [fill_drain]
  exact ⟨U.pumpChart P w⟩

theorem stream_wide {w v} (h : w ≤ v) :
    Nonempty (AI ((stream U P w).seq (poolWide U P h))
      ((basinWide U P h).seq (stream U P v))) := by
  have d := drain_equiv U P v
  have s := U.tankIncl_sat P v
  refine ⟨(d.full.seq s.full).preimageAI (d.faithful.seq s.faithful) ?_⟩
  rw [AF.seq_assoc, AF.seq_assoc, wide_drain_incl]
  exact (dry U P w).some.trans (((dry U P v).some.pre (basinWide U P h)).symm)

end OAI.NumberTheory.Langlands.Reservoir
