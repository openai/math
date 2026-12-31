module

import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Cash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Local
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Hardy tensor and spectator law
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a a' : Nozzle D X} {b b' : Nozzle D Y}

omit [Serre.Available] in
private lemma reward_tensor {A B : R.Bundle} {U : A.Cut} {V : B.Cut}
    (hu : A.Rational U) (hv : B.Rational V) (s t : ℝ)
    (x y : ℝ) (hx : (x : EReal) = A.degree.reward s U)
    (hy : (y : EReal) = B.degree.reward t V) :
    (A.tensor B).degree.reward (s+t) (U.tensor V) =
      ((x * rk V + y * rk U : ℝ) : EReal) := by
  rw [Degree.reward, Bundle.degree_apply, Bundle.d_tensor hu hv, Sb.rk_tensor]
  change A.d U * ↑(rk V) + B.d V * ↑(rk U) + _ = _
  rw [hu.d_eq_subbundle, hv.d_eq_subbundle,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
  rw [Degree.reward, Bundle.degree_apply, hu.d_eq_subbundle, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hx
  rw [Degree.reward, Bundle.degree_apply, hv.d_eq_subbundle, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hy
  rw [hx, hy, EReal.coe_eq_coe_iff]
  ring

theorem FiniteAt.rational {i} (h : FiniteAt a i) : (purse X i).Rational (a.cut i) :=
  Bundle.d_ne_bot.mp h

theorem FiniteAt.tensor {i} (ha : FiniteAt a i) (hb : FiniteAt b i) :
    FiniteAt (a.tensor b) i := by
  rw [FiniteAt, cut_tensor]
  exact Bundle.d_ne_bot.mpr (ha.rational.tensor hb.rational)

variable [ChargeTensorAPI]

private lemma tends_product (a : Nozzle D X) (hb : Hard b) (t : ℝ)
    (J : ∀ i, CutTilt (Sb ((Dye X).rep i))) {r : ℝ}
    (h : Tendsto (fun i => pay a t i (J i)) U.f (𝓝 r)) :
    Tendsto (fun i => pay (a.tensor b) t i ((J i).refMap (fun s => s.tensor ⊤))) U.f
      (𝓝 (len _ Y * r)) := by
  apply (hb.full.mul h).congr_dist
  have hi : Tendsto (tab b 0) U.f (𝓝 0) := hb.small
  have hlim := ((hi.const_mul 2).sub hb.massScore_zero).mul (rank_wrap X a.cut)
  rw [mul_zero, sub_zero, zero_mul] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [dist_comm, Real.dist_eq, tab, add_zero, pay, pay, cut_tensor]
  have e : (a.tensor b).c i + t = a.c i + t + b.c i := add_right_comm ..
  rw [e]
  simp only [Sb.tensor_top]
  exact concentration (A := purse X i) (a.cut i) (hb.finite i).rational
    (J i) (a.c i + t) _ _ (hb.finite i).coe

theorem Small.tensor (ha : Small a) (hb : Hard b) : Small (a.tensor b) := by
  have h : Tendsto (fun i => pay a 0 i []) U.f (𝓝 0) := by simpa only [pay_nil] using! ha
  simpa only [mul_zero, CutTilt.refMap_nil, pay_nil, Small] using
    tends_product a hb _ _ h

theorem Hard.tensor (ha : Hard a) (hb : Hard b) : Hard (a.tensor b) where
  finite i := (ha.finite i).tensor (hb.finite i)
  small := ha.small.tensor hb
  full := by
    simp only [cut_tensor, len_tObj]
    exact (ha.full.mul hb.full).congr fun _ => (Sb.rk_tensor ..).symm
  score := by
    have h := EReal.tendsto_coe.mpr
      ((ha.massScore_zero.mul hb.full).add (hb.massScore_zero.mul ha.full))
    rw [zero_mul, zero_mul, add_zero, EReal.coe_zero] at h
    refine h.congr fun i => ?_
    rw [score_eq, cut_tensor]
    exact (reward_tensor (ha.finite i).rational (hb.finite i).rational (a.c i) (b.c i)
      _ _ (ha.finite i).coe (hb.finite i).coe).symm

theorem Settles.tensor (ha : Settles a a') (hb : Settles b b') (h : Small (a.tensor b)) :
    Settles (a.tensor b) (a'.tensor b') where
  small := h
  hard := ha.hard.tensor hb.hard
  diff := by
    have hl := ha.diff.add hb.diff
    rw [add_zero] at hl
    exact hl.congr fun _ => sub_add_sub_comm ..
  below := by
    filter_upwards [ha.below, hb.below] with i hi hj
    rw [cut_tensor, cut_tensor]
    exact Sb.tensor_mono hi hj

theorem Soft.tensor (ha : Soft a) (hb : Hard b) : Soft (a.tensor b) :=
  (ha.choose_spec.tensor hb.settles (ha.small.tensor hb)).soft

omit [ChargeTensorAPI] in
theorem amber_tensor (s : Sb X) (t : Sb Y) :
    (amber U R).toAF.sub (s.tensor t) =
      ((amber U R).toAF.sub s).tensor ((amber U R).toAF.sub t) := by
  rw [(amber U R).toSTFun.sub_tensor (amber_exact U R).rightExact,
    amber_mul, IsoA.refl_hom, Mor.aid_push]

variable [NozzleAPI] [U.CI]

private theorem spectator_hard (ha : Hard a) (hb : Hard b)
    (t : ℝ) (J : CutTilt (Sb (Dye X))) :
    cash (a.tensor b) t (J.refMap (fun s => s.tensor (⊤ : Sb (Dye Y)))) = len _ Y * cash a t J := by
  have h := tends_product a hb _ _ (ha.soft.tendsto_bare t J)
  simp only [← CutTilt.refMap_comp] at h
  let f (s : Sb (Dye X)) : Seeds (X ⊗ₒ Y) := fun i => (bare X s i).tensor ⊤
  have e (s) : wrap (X ⊗ₒ Y) (f s) = s.tensor (⊤ : Sb (Dye Y)) := by
    refine ((rawPlan U R).sub_tensor (Dye X) (Dye Y) (bare X s) (fun i => ⊤)).trans ?_
    rw [(rawPlan U R).sub_top]
    exact congrArg (fun K => K.tensor (⊤ : Sb (Dye Y))) (wrap_bare X _)
  have hl := (ha.tensor hb).soft.tendsto_pay J f (tendsto_const_nhds (x := t))
  simp only [e] at hl
  exact tendsto_nhds_unique hl h

theorem cash_tensor (ha : Soft a) (hb : Soft b) (h : Small (a.tensor b))
    (t : ℝ) (J : CutTilt (Sb (Dye X))) :
    cash (a.tensor b) t (J.refMap (fun s => s.tensor (⊤ : Sb (Dye Y)))) = len _ Y * cash a t J := by
  obtain ⟨a',ha⟩ := ha
  obtain ⟨b',hb⟩ := hb
  rw [(ha.tensor hb h).same, ha.same]
  exact spectator_hard ha.hard hb.hard t J

theorem buy_tensor (ha : Soft a) (hb : Soft b) (h : Small (a.tensor b))
    (t : ℝ) (J : CutTilt (Sb X)) :
    buy (a.tensor b) t (J.refMap (fun s => s.tensor ⊤)) = len _ Y * buy a t J := by
  rw [buy, buy, ← cash_tensor ha hb h]
  simp only [← CutTilt.refMap_comp, Function.comp_def, amber_tensor, AF.sub_top]

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
