module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceHinge
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalInsertion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Tracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Needle
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Seep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Flash
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelRecovery
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Sentry
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Repeat

/-!
# Leakage of tracking lines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

open Tint

private theorem sat_mono_into {S : Arith} {A : S.Bundle} {x y : A.Cut}
    (hk : A.Rational y) (h : x ≤ y) :
    A.sat x ≤ A.sat y := by
  apply hk.le_sat_iff.mpr
  conv_lhs => unfold Bundle.sat
  split
  · rename_i hs
    exact le_trans hs.choose_spec.1.le h
  · simp

variable [HaveContact] [LevelSourceAPI] [TowerCompletionAPI] [Base.BallotAPI]
    {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {J I : Type} [Finite J] {y : J} {e : T.Active y} [e.Valid]
    {U : UFrame I} {p : Passage U (fun _ => B.R) e.R}
    {z : I → J → T.Z}

variable {d : Diagonal p e.m} {b : T.Beacon} {j : J} {r : Reel U.f}

private theorem covered (A : T.Atlas) [A.Valid] {q : LieQuotient T.K}
    {D E x f : Profile T.K} {w : ℝ} (hw : 0 ≤ w) {L : Lines T.K e.R}
    (hn : Needle T) (h : Reaches q D E f) (hD : Continuous D) (hx : E ≤ x)
    (hf : f.mass ≤ w) (hE : (A.tape.T w).Rational (A.label.kernel w E))
    (hd : e.Reads z d) (hz : ∀ i, (z i j).2 = 1)
    (hc : ∀ i, r.center i = -(z i j).1.toAdd)
    (ht : b.Tracks p r L)
    (hk : (e.F.bundle (A.wire hw)).Rational (e.cut (A.kernel y hw f))) :
    let V := e.F.bundle (A.wire hw)
    Seeps (L.negative D) (V.sat (e.cut (A.kernel y hw f))) (V.sat (e.cut (A.kernel j hw x))) := by
  have hz' : Tendsto (fun i => (z i j).1.toAdd) U.f atBot :=
    (tendsto_neg_atTop_atBot.comp r.high).congr fun i => by
      rw [Function.comp_apply,hc,neg_neg]
  obtain ⟨k,hkr⟩ := A.recover_active d hw f hk
  have g := A.recover_passive hw hd j hz' E hE
  refine le_trans (sat_mono_into g.rat (show e.cut (A.kernel j hw x) ≤ _ from
    e.emb.app_le_app.mpr (A.kernel_antitone j hw hx))) ?_
  rcases le_total w E.mass with hm|hm
  · have hz : A.kernel j hw E = ⊥ := by
      refine (eq_of_le_of_rk_ge bot_le ?_).symm
      rw [A.rk_kernel, max_eq_right (sub_nonpos.mpr hm),mul_zero,
        (T.prod J).rk_bot]
    have hz' : e.cut (A.kernel j hw E) = ⊥ := by
      rw [hz]; exact e.emb.app_bot
    rw [hz',Bundle.sat_bot]; exact bot_le
  refine k.seep g (ht D hD (-1)) ?_
  have step := b.flash hn h A.isTape hf hm hkr
  filter_upwards [g.stable.rational, r.cofinite step] with i hr hi
  rw [hc]
  refine ⟨b.roll_nonpos _ _ _ (by norm_num),
    seeps_sum _ _ (fun _ => b.ink_nonpos _ _ _ (by norm_num))
    (fun _ _ => b.ink_apart_of_ne (by norm_num) (by norm_num)) ?_⟩
  exact fun p hp => hi p hp _ (hz i) hr

omit [HaveContact] [LevelSourceAPI] [TowerCompletionAPI] [Base.BallotAPI] [B.Valid] [T.Valid] in
private theorem move_reach {q : LieQuotient T.K} {D E f : Profile T.K}
    (h : Reaches q D E f) (v : T.Z) :
    Reaches q (hinge v D) E (f.right v) := by
  intro a z y he ha hb
  rw [hinge_apply] at hb ⊢
  have g := h (a*v⁻¹) (v*z) (v*y) (by rw [map_mul,map_mul,he]) ha
    (pos_of_mul_pos_right hb (scale_pos v).le)
  rw [mul_assoc a,inv_mul_cancel_left,scale_mul,scale_inv,← div_eq_mul_inv (scale a),
    div_div_eq_mul_div,mul_comm (D _)] at g
  exact g

theorem leaks_tracks (hn : Needle T) (hd : e.Reads z d) (hz : ∀ i, (z i j).2 = 1)
    (hc : ∀ i, r.center i = -(z i j).1.toAdd)
    (g : e.Diagonal) (hj : j ≠ y) (ht : b.Tracks p r (g.lines j hj))
    (A : T.Atlas) [A.Valid]
    (x : Profile T.K) (hx : ∀ᵐ z ∂kappa T.K, LowerSemicontinuousAt x.toFun z) (v : T.Z) :
    ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ D ≤ x, x.mass - D.mass ≤ ε ∧
      ∀ᶠ f in Profile.thin T.K, ∀ (w : ℝ) (_ : c ≤ w) (hw : 0 ≤ w),
        g.Through j hj A x (hinge v D) (f.right v) hw := by
  intro c cpos ε hε
  obtain ⟨D,E,hmargin,hEx,hε',hr⟩ := A.sentry x hx hε
  obtain ⟨q,hq⟩ := reaches_of_margin hmargin
  refine ⟨D,hmargin.le.trans hEx,hε',?_⟩
  filter_upwards [hq, (KernelSource.thin_mass_zero (G:=T.K)).eventually_le_const cpos]
    with f hf hf' w hcw hw
  dsimp only [Active.Diagonal.Through]
  intro hk
  rw [← Bundle.dark, ← Bundle.eclipse_top _ ((g.lines j hj).negative_le _)]
  exact covered A hw hn (move_reach hf v) (hinge_continuous v _ hmargin.continuous) hEx
    ((Profile.mass_right f v).le.trans (hf'.trans hcw)) (hr w hw) hd hz hc ht hk

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
