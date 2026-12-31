module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Inputs.Gallery
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Shadow
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.Rack.LimitAPI
import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Boiler
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.LimitSolar
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Remaining inputs for screening -/

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open Rack EN

public theorem haveSpan : HaveSpan := by
  constructor
  intro C _ _ S P
  refine ⟨⟨_, (S.span P).incl,
    fun h => ⟨⟨_, span_has h⟩, rfl⟩,
    span_generates P, fun k => (S.span P).cone ?_⟩⟩
  intro A x hx r hr
  obtain hr | rfl := hr.lt_or_eq
  · exact span_has_dilate hr.le (fun _ _ h => span_has (k hr h)) hx
  · rw [zero_dilate]
    exact (S.span P).zero A

namespace Axis

variable [ResizeTheory.{0}] [LimitTheory.{0}] [JTheory.{0}]
  {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ} {S : Stage C n}
  (D : Axis S)

lemma boiler (p : RefSite I) : Nonempty (D.Boiler p) := by
  choose T h using fun i : ℕ => ResizeTheory.exists_resize (D.seat p ↑i) 1 zero_lt_one
  obtain ⟨L, ⟨l⟩⟩ := LimitTheory.exists_limit UFrame.omega.ultra T
  exact ⟨{
    head := T
    r := fun i => (h i).some
    L := L
    lim := l
    center hx he := l.centered hx.rep (.of_forall he)
    pure _ := l.pure
  }⟩

lemma warm [BT.AptAPI.{0}] [LimitAPI] : Nonempty D.Warm := by
  let F p := (D.boiler p).some
  refine ⟨{
    L := fun p => (F p).L
    w := fun p => (F p).w
    dist_w p := (F p).dist_w
    zero p := (F p).zero
    shift_eq p := (F p).shift_eq
    act p := (F p).act
    mul p := (F p).mul
    sum p := (F p).sum
    centered p := (F p).centered
    pure := (F _).pure_gen
    jensen := ?_
  }⟩
  intro p Ω _ J hj g hg
  obtain ⟨G, s, h⟩ := LimitAPI.sound_rebase (F p).lim (F p).r hj hg
  refine ⟨G, s, ?_⟩
  intro A x hx hz
  exact h x (fun i s => D.heat p (x s) (i+0)) _ hx
    (fun i => hz _ (by positivity))
    (fun i s t => D.heat_dist ..)
    (fun s => ((F p).strong ..).rep)
    (fun s => (F p).centered (hg.centered hx s) _)

end Axis

public theorem inputs [ResizeTheory.{0}] [LimitTheory.{0}] [JTheory.{0}]
    [BT.AptAPI.{0}] [LimitAPI] : Inputs where
  warm D := D.warm
  resize_gen f := Axis.resize_dilate f
  resize_preserves := by
    intro C _ _ B L k f Ω _ J _ g hg
    refine ⟨_, ⟨LimitAPI.joint_resize f hg.toJoint, ?_, ?_⟩, fun _ _ hx => ⟨_, hx, rfl⟩⟩
    · rintro A _ ⟨x, hx, rfl⟩
      have hc : LipschitzWith ⟨k, f.pos.le⟩ (f.toFun : B A → L A) :=
        LipschitzWith.of_dist_le_mul fun _ _ => (f.dist_eq ..).le
      exact hc.continuous.comp (hg.continuous hx)
    · rintro A _ ⟨x, hx, rfl⟩ s
      exact Axis.resize_center f (B.centered_zero A) (hg.centered hx s)

end OAI.NumberTheory.Langlands.LMS.ScreenProof
