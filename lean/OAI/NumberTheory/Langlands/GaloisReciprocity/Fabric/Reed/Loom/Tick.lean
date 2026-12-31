module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Warp
public import OAI.MeasureTheory.Langlands.AddsTo
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Integrating layers from zero
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open MeasureTheory.Langlands

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory

section
omit [Kit]

abbrev ticks (m : ℝ) := volume.restrict (Set.Ioc 0 m)

theorem tick_const {m : ℝ} (h : 0 ≤ m) (C : ℝ) :
    AddsTo (ticks m) (fun _ => C) (m*C) := by
  have k : (ticks m).real Set.univ = m := by simp [ticks,Measure.real,h]
  simpa only [k] using AddsTo.const (ticks m) C

variable {P : Type*} [CompleteLattice P] [Ranked P] [CutOK P] {m : ℝ}

theorem tick_ind {F : Score2 P} (h : F.InRange 0 m) (d : P) :
    AddsTo (ticks m) (fun t => rk (d ⊓ F.ge t)) (F.pair (Score2.ind d)) := by
  obtain ⟨hi,k⟩ := Score.pair_ind_by_layer F.l2.l1 d
  apply AddsTo.of_indicator measurableSet_Ioc
  apply AddsTo.congr ⟨hi,k.symm⟩
  intro t
  rcases le_or_gt t 0 with h0|h0
  · simp [h0,h.ge_eq_top h0,Set.indicator,h0.not_gt]
  rcases le_or_gt t m with hm|hm
  · simp [Set.indicator,hm,h0,h0.not_ge]
  · simp [h0.not_ge,h.ge_eq_bot hm,Set.indicator,hm.not_ge]

theorem tick_mean {F : Score2 P} (h : F.InRange 0 m) :
    AddsTo (ticks m) (fun t => rk (F.ge t)) F.mean := by
  rw [← Score.pair_ind_top]
  exact (tick_ind h ⊤).congr (fun t => by rw [top_inf_eq])

end

variable (x : L.Cut X i)

theorem tick_answer :
    AddsTo (ticks X.mass) (fun t => 1 - rk (L.answer x t)) (X.mass * rk x) := by
  rw [← flash_mean]
  exact (tick_mean (L.flash_range x)).congr fun t => by rw [answer,rk_raw,sub_sub_cancel]

theorem tick_spatter (hx : 0 < X.mass) (z : L.Cut Y i) :
    AddsTo (ticks X.mass) (fun t => rk (z ⊓ L.spatter Y ((L.flash x).ge t)))
      (X.mass * ((L.reduce Y).flag (L.fire x)).pair (Score2.ind z)) := by
  rw [fire,Beam.flag_scale,Score2.toScore_scale,Score.scale_pair _ _ (inv_nonneg.mpr hx.le),
    mul_inv_cancel_left₀ hx.ne']
  exact tick_ind ((L.reduce Y).flag_inRange (L.flash_range x)) z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
