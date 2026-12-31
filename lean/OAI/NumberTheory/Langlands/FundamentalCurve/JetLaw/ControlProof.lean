module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
import OAI.Combinatorics.Langlands.LatExpr.Value

/-!
# Local control of jet-law expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {A : R.Bundle} (γ : ReturnGerm P)

namespace Probe

theorem window_mark [GermWindowAPI] (b c) :
    (mark (A := A) c).window γ b = γ.mark A b c := by
  rw [window, ← γ.mark_cutOf]
  rcases le_total 0 c with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h, γ.mark_of_nonpos A b h, γ.mark_of_nonpos A b le_rfl]

variable [GermSpecAPI] {γ} (hg : γ.Good) {b c : ℝ}
include hg

theorem Near.bound {X Y : Probe A} {d} (hb : 0 ≤ b) (h : Near b d X Y) :
    dist (X.window γ b) (Y.window γ b) ≤ d := by
  cases h with
  | @cuts X Y near =>
    apply le_trans (hg.dist_bar_le A b X Y)
    rw [max_eq_left hb]
    exact le_of_tendsto ((γ.tendsto_rdist (fun i => X i.1) (fun i => Y i.1)).const_mul b)
      (Filter.Eventually.of_forall fun i => near i.1)
  | marks near =>
    rw [window_mark,window_mark]
    exact (γ.dist_mark_le ..).trans near
  | arbitrary big =>
    change rdist _ _ ≤ _
    apply le_trans _ big
    rw [rdist_eq, ← show rk (⊤ : γ.Cut A b) = _ from
      (γ.rk_top A b).trans (congrArg (· * _) (max_eq_left hb))]
    exact (sub_le_self _ ((γ.depthValid ..).rk_nonneg _)).trans (rk_mono le_top)

theorem project_window (le : c ≤ b) (x : Probe A) :
    γ.project A b c (x.window γ b) = x.window γ c := by
  cases x with
  | mark => rw [window_mark,window_mark,γ.project_mark A le]
  | cut => exact hg.project_bar A le _

theorem error (le : c ≤ b) (x : Probe A) :
    dist (x.window γ b) (γ.inflate A b c (x.window γ c)) ≤ (b - c) * A.rank := by
  rw [← project_window hg le]
  exact (γ.dist_inflate_project A le _).trans (γ.rk_mark_le A le)

end Probe

variable [GermSpecAPI]

theorem colen_inflate {b c : ℝ} (le : c ≤ b)
    {ι : Type*} (e : LatExpr ι) (X : ι → Probe A) :
    colen γ c e X = gap ⊤ (e.eval fun i => γ.inflate A b c ((X i).window γ c)) := by
  have gc := (γ.project_gc A b c).galois
  rw [colen, ← γ.gap_inflate A le, gc.u_top]
  exact congrArg _ (e.eval_eq _ (γ.inflate_sup A le) (fun _ _ => gc.u_inf) fun _ => rfl)

theorem control {γ} (hg : ReturnGerm.Good (P := P) γ) : Control γ A where
  upper {_} hb {_} e X := by
    rw [colen,gap,γ.rk_top,max_eq_left hb]
    exact sub_le_self _ ((γ.depthValid ..).rk_nonneg _)
  compare {b c} hb _hc {_} e {X Y} d near := by
    have h := le_max_left b c
    have h' := le_max_right b c
    rw [colen_inflate γ h, colen_inflate γ h', gap, gap, top_inf_eq, top_inf_eq,
      sub_sub_sub_cancel_left, abs_sub_comm]
    apply le_trans (abs_rk_sub_le_rdist ..)
    apply e.rdist_eval_le_cost
    intro i
    change dist (γ.inflate A _ b ((X i).window γ b)) _ ≤ _

    rw [add_comm]
    apply le_trans (dist_triangle _ (γ.inflate A _ b ((Y i).window γ b)) _)
    rw [γ.dist_inflate A h]
    apply add_le_add ((near i).bound hg hb)
    rcases le_total c b with le|le
    · rw [max_eq_left le, γ.inflate_self, abs_of_nonneg (sub_nonneg.mpr le)]
      exact Probe.error hg le _
    · rw [max_eq_right le, γ.inflate_self, dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)]
      exact Probe.error hg le _

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
