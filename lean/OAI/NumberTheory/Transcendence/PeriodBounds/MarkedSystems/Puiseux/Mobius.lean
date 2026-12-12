module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Möbius reparametrization of tangential markings

Given `l` with `q l = a`, the map `w ↦ aw / (1 + (a - 1)w)` lifts to the
marked spaces near the cusp. It preserves the monodromy matrices in the
new logarithmic coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter _root_.Topology Function.Periodic

namespace Puiseux

variable (a : ℚ) (l : ℂ)

@[simp] lemma tip_zero : tip a 0 = 0 := by simp [tip]

@[simp] lemma tip_one (w : ℂ) : tip 1 w = 0 := by simp [tip]

lemma tip_analytic : AnalyticAt ℂ (tip a) 0 := by
  unfold tip
  exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).clog
    (by simp)).neg.div_const

lemma tip_lim :
    Tendsto (fun z => tip a (q z)) (comap Complex.im atTop) (𝓝 0) := by
  rw [q_eq, ← tip_zero a]
  exact (tip_analytic a).continuousAt.tendsto.comp
    ((qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds)

/-- Sector coordinate after the change. -/
def turn (a : ℚ) (l z : ℂ) : ℂ := z + l + tip a (q z)

lemma turn_step (z : ℂ) : turn a l (z + 1) = turn a l z + 1 := by
  rw [turn, turn, q_add_one]
  abel

lemma turn_lim : Tendsto (turn a l) (comap Complex.im atTop) (comap Complex.im atTop) := by
  rw [tendsto_comap_iff]
  simp only [Function.comp_def, turn, Complex.add_im]
  exact (tendsto_comap.atTop_add tendsto_const_nhds).atTop_add
    ((Complex.continuous_im.tendsto _).comp (tip_lim a))

variable {a l}

lemma q_tip {w} (hw : 1 + (a - 1 : ℂ) * w ≠ 0) :
    q (tip a w) = (1 + (a - 1 : ℂ) * w)⁻¹ := by
  rw [q, tip, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero,
    Complex.exp_neg, Complex.exp_log hw]

lemma q_turn (hl : q l = a) {z} (hz : 1 + (a - 1 : ℂ) * q z ≠ 0) :
    q (turn a l z) = a * q z / (1 + (a - 1 : ℂ) * q z) := by
  rw [turn, q_add, q_add, hl, q_tip hz, mul_comm (q z), div_eq_mul_inv]

private lemma turn_small (a : ℚ) (l : ℂ) :
    ∃ shrink : ℝ → ℝ, Continuous shrink ∧ (∀ r, 0 < r → 0 < shrink r) ∧
      ∀ r z, ‖q z‖ < shrink r → ContinuousAt (turn a l) z ∧ ‖q (turn a l z)‖ < r := by
  let b := ‖q (l + tip a 0)‖ + 1
  have bp : 0 < b := by unfold b; positivity
  have cb : ContinuousAt (fun w => ‖q (l + tip a w)‖) 0 :=
    (continuous_q.continuousAt.comp
      (continuousAt_const.add (tip_analytic a).continuousAt)).norm
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((tip_analytic a).eventually_analyticAt.and
      (cb.eventually (gt_mem_nhds (a := b) (lt_add_one _))))
  refine ⟨fun r => min δ (r/b), continuous_const.min (continuous_id'.div_const b),
    fun r hr => lt_min hδ (div_pos hr bp), fun r z hz => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
  obtain ⟨ct,ht⟩ := h (show dist (q z) 0 < δ by simpa)
  refine ⟨(continuousAt_id.add continuousAt_const).add
    (ct.continuousAt.comp continuous_q.continuousAt), ?_⟩
  rw [turn, add_assoc, q_add, norm_mul]
  exact (mul_le_mul_of_nonneg_left (le_of_lt ht) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ bp).mp hz₂)

end Puiseux

namespace Cage

open Puiseux

variable {H J : Hall} {C : Cage H} {D : Cage J} {f : Pass H J}
  {a : ℚ} {l : ℂ} {g : Hom C.W D.W}

namespace MobiusChange

variable (hg : C.MobiusChange D f a g)
include hg

lemma pt_base (x : C.W.Pt) :
    D.baseHom.pt (g.pt x) = f.pt (C.baseHom.pt x) :=
  congrArg (fun h => h.pt x) hg.base

lemma denom_unit : IsUnit (1 + algebraMap ℚ C.B (a - 1) * C.w) := by
  let i := algebraMap ℚ C.B
  have e : (1 + i (a-1) * C.w) * (i a - i (a-1) * (show C.B from g.ψ D.w)) = i a := by
    linear_combination -i (a-1) * hg.frac
  have hh := hg.ne.isUnit.map i
  rw [← e,IsUnit.mul_iff] at hh
  exact hh.1

lemma denom (x : C.W.Pt) : 1 + (a - 1 : ℂ) * x C.w ≠ 0 := by
  let u : C.B →+* ℂ := x.toRingHom
  have h := (hg.denom_unit.map u).ne_zero
  rw [map_add,map_one,map_mul,u.map_rat_algebraMap,map_sub,map_one] at h
  exact h

lemma pt_w (x : C.W.Pt) :
    g.pt x D.w = a * x C.w / (1 + (a - 1 : ℂ) * x C.w) := by
  rw [eq_div_iff (hg.denom x)]
  let u : C.B →+* ℂ := x.toRingHom
  have h := congrArg u hg.frac
  simp only [map_mul,map_add,map_one,map_sub,u.map_rat_algebraMap] at h
  exact h

lemma pt_sky (hl : q l = a) (p : C.sky)
    (h : D.Good (f.lift p.val.1) (turn a l p.val.2)) :
    g.pt (C.skyPt p) = D.skyPt ⟨(_, _),h⟩ := by
  apply D.pt_ext
  · simp [hg.pt_base, skyPt]
  · have ne := hg.denom (C.skyPt p)
    simp [skyPt] at ne
    simp [hg.pt_w, skyPt]
    exact (q_turn hl ne).symm

lemma exists_under (T : C.TangentialMarking) (S : D.TangentialMarking) (hl : q l = a) :
    ∃ g' : Pass C.W D.W, g'.toHom = g ∧ T.Under S f a g' l := by
  obtain ⟨sh,csh,psh,hsh⟩ := turn_small a l
  let r' x := D.r (J.loc (f.lift x))
  let r x := min (C.r (H.loc x)) (sh (r' x))
  have cr : Continuous r := by unfold r r'; fun_prop
  have pr x : 0 < r x := lt_min (C.r_pos T.cusp _) (psh _ (D.r_pos S.cusp _))
  let U := {p : H.Mark × ℂ | p.2 ∈ sector (r p.1)}
  have : SimplyConnectedSpace U := simplyConnected_sectors cr pr
  have hu (p : U) : ‖q p.val.2‖ < r p.val.1 := p.2
  let i (p : U) : C.sky := ⟨p.val, (lt_min_iff.mp (hu p)).1⟩
  have small (p : U) := hsh (r' p.val.1) _ (lt_min_iff.mp (hu p)).2
  let j (p : U) : D.sky :=
    ⟨(f.lift p.val.1, turn a l p.val.2), (small p).2⟩
  have ci : Continuous i := by unfold i; fun_prop
  have cj : Continuous j := by
    refine Continuous.subtype_mk ((by fun_prop : Continuous (fun p : U => f.lift p.val.1)).prodMk
      (continuous_iff_continuousAt.mpr fun p => ?_)) _
    exact (small p).1.comp (f := fun p : U => p.val.2) (continuous_subtype_val.snd.continuousAt)
  have eq (p : U) :
      g.pt (C.W.loc (T.onSky (i p))) = D.W.loc (S.onSky (j p)) := by
    rw [T.loc_onSky,S.loc_onSky]
    exact hg.pt_sky hl (i p) (j p).2
  obtain ⟨p⟩ := (inferInstance : Nonempty U)
  obtain ⟨g',e,he⟩ := g.through _ _ (eq p)
  subst g
  have eq' : g'.lift ∘ T.onSky ∘ i = S.onSky ∘ j :=
    D.W.covering.eq_of_comp_eq
      (g'.lift.continuous.comp (T.onSky.continuous.comp ci)) (S.onSky.continuous.comp cj)
      (funext fun p => (g'.loc_lift _).trans (eq p)) p he
  refine ⟨g',rfl,hg,hl,fun x => ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (threshold (r x)))] with z hz
  exact congrFun eq' ⟨(x,z),(mem_sector_iff (pr x) z).mpr hz⟩

end MobiusChange

namespace TangentialMarking.Under

variable {T : C.TangentialMarking} {S : D.TangentialMarking} {k : Pass C.W D.W}

lemma eventually_mark (h : T.Under S f a k l) (x : H.Mark) :
    ∀ᶠ z in comap Complex.im atTop,
      C.Good x z ∧ D.Good (f.lift x) (turn a l z) ∧
      k.lift (T.atZ x z) = S.atZ (f.lift x) (turn a l z) :=
  (C.eventually_good T.cusp x).and
    (((turn_lim a l).eventually (D.eventually_good S.cusp _)).and (h.mark x))

lemma mon {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
    (h : T.Under S f a k l) (V : ArithmeticSystem p D.W n) :
    T.mon (V.pull k) = S.mon V := by
  have := (invQParam_tendsto zero_lt_one).neBot
  have ts : Tendsto (fun z => z + 1) (comap Complex.im atTop) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simp [Function.comp_def]
    exact tendsto_comap
  obtain ⟨z,⟨hz,hd,e⟩,-,-,e'⟩ :=
    ((h.eventually_mark H.zero).and (ts.eventually (h.eventually_mark H.zero))).exists
  rw [T.mon_shift _ hz, S.mon_shift _ hd, ArithmeticSystem.pull_shift]
  rw [turn_step] at e'
  congr 1

end TangentialMarking.Under

end Cage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
