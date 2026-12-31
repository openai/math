module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Cash

/-!
# Time action and trimming

On-clock laws are consequences of Sample optimizer laws.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac NNReal
open ArithmeticIntersections Arith Spindle Filter Topology

variable {R : Arith} [R.Ambient]
  {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

def ratio (z : TimeGroup G) : ℝ≥0 := ⟨z.scale, z.scale_pos.le⟩

abbrev natFee (W : R.N) (J : CutTilt (Sb W)) :=
  (R.ofN W).degree + (J.refMap R.nGen.sub).charges

class OnClock : Prop where
  wins {W : R.N} (x : D.sub.sys.pred W) (t : ℝ) :
    ∃ y ≤ x, (R.ofN W).degree.reward t (D.sub.incl y) =
      ((R.ofN W).degree.capacity (D.sub.incl x) t : EReal)
  score {W : R.N} (x : D.sub.sys.pred W) (z : TimeGroup G) (t : ℝ) :
    (R.ofN W).degree.reward (z.scale * t) (D.sub.incl (D.action.act z x)) =
      (z.scale : EReal) * (R.ofN W).degree.reward t (D.sub.incl x)
  cap {W : R.N} (x : D.sub.sys.pred W) (z : TimeGroup G) (t : ℝ) (J : CutTilt (Sb W)) :
    (natFee W (J.rescale (ratio z))).capacity (D.sub.incl (D.action.act z x)) (z.scale * t) =
      z.scale * (natFee W J).capacity (D.sub.incl x) t

variable {D} [OnClock D]
  {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {X : Clear U R}
  {a b : Nozzle D X}

theorem soft_of_tab (ha : Small a)
    (h : Tendsto (tab a 1) U.f (𝓝 (len _ X))) : Soft a := by
  choose y hy he using fun i => OnClock.wins (a.k i) (a.c i + 1)
  let b : Nozzle D X := ⟨a.c,y⟩
  have hle (i) : b.cut i ≤ a.cut i := hy i
  have hs (i) : b.score i (b.cut i) = ((tab a 1 i - rk (b.cut i) : ℝ) : EReal) := by
    rw [score_eq, Degree.reward_shift _ _ (a.c i + 1)]
    have : (purse X i).degree.reward (a.c i + 1) (b.cut i) = tab a 1 i := he i
    rw [this, show b.c = a.c from rfl, sub_add_cancel_left, neg_one_mul, ← EReal.coe_add]
    rfl
  have hl : Tendsto (fun i => rk (b.cut i)) U.f (𝓝 (len _ X)) := by
    have lo := h.sub ha
    rw [sub_zero] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo (tendsto_mass X) (fun i => ?_)
      (fun i => (rk_mono le_top).trans_eq (Sb.rk_top _))
    have e : b.score i (b.cut i) ≤ (tab a 0 i : EReal) := le_tab a (hle i)
    rw [hs, EReal.coe_le_coe_iff] at e
    exact sub_le_comm.mp e
  refine ⟨b,ha,⟨?_,hl,?_,?_⟩,?_,.of_forall hle⟩
  · intro i
    rw [FiniteAt, ne_eq, ← Degree.reward_eq_bot (v := b.c i), ← score_eq, hs]
    exact EReal.coe_ne_bot _
  · have t := EReal.tendsto_coe.mpr (h.sub hl)
    rw [sub_self, EReal.coe_zero] at t
    exact t.congr fun i => (hs i).symm
  · exact squeeze_zero (tab_nonneg b 0) (fun i => Degree.capacity_mono _ (hle i) _) ha
  · simp [b]

private lemma moved_score {i : I} (ha : FiniteAt a i) (z : I → TimeGroup G) :
    (a.move z).score i ((a.move z).cut i) =
      (((z i).scale * massScore a i : ℝ) : EReal) := by
  rw [EReal.coe_mul, ha.coe]
  exact OnClock.score (a.k i) (z i) (a.c i)

theorem FiniteAt.move {i : I} (ha : FiniteAt a i) (z : I → TimeGroup G) : FiniteAt (a.move z) i := by
  rw [FiniteAt, ne_eq, ← Degree.reward_eq_bot (v := (a.move z).c i), ← score_eq,
    moved_score ha]
  exact EReal.coe_ne_bot _

variable [TopologicalSpace G] {z : I → TimeGroup G} {w : TimeGroup G}

theorem Small.move (ha : Small a) (hz : Tendsto z U.f (𝓝 w)) : Small (a.move z) := by
  have h := ((TimeGroup.continuous_scale.tendsto w).comp hz).mul ha
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  simp only [tab, add_zero]
  have e := (OnClock.cap (a.k i) (z i) (a.c i) []).symm
  simp only [natFee, CutTilt.refMap_nil, CutTilt.rescale_nil,
    CutTilt.charges_nil, add_zero] at e
  exact e

theorem Hard.move (ha : Hard a) (hz : Tendsto z U.f (𝓝 w)) : Hard (a.move z) where
  finite i := (ha.finite i).move z
  full := ha.full.congr fun i => ((D.action.act (z i)).rk_app (a.k i)).symm
  score := by
    have h := EReal.tendsto_coe.mpr
      (((TimeGroup.continuous_scale.tendsto w).comp hz).mul ha.massScore_zero)
    rw [mul_zero, EReal.coe_zero] at h
    exact h.congr fun i => (moved_score (ha.finite i) z).symm
  small := ha.small.move hz

theorem Settles.move (ha : Settles a b) (hz : Tendsto z U.f (𝓝 w)) :
    Settles (a.move z) (b.move z) where
  small := ha.small.move hz
  hard := ha.hard.move hz
  diff := by
    have h := ((TimeGroup.continuous_scale.tendsto w).comp hz).mul ha.diff
    rw [mul_zero] at h
    exact h.congr fun _ => mul_sub ..
  below := by
    filter_upwards [ha.below] with i hi
    exact (D.action.act (z i)).app_le_app.mpr (show b.k i ≤ a.k i from hi)

theorem Soft.move (ha : Soft a) (hz : Tendsto z U.f (𝓝 w)) : Soft (a.move z) :=
  (ha.choose_spec.move hz).soft

theorem buy_move [NozzleAPI] [U.CI] (ha : Soft a) (w : TimeGroup G)
    (t : ℝ) (J : CutTilt (Sb X)) :
    buy (a.move (fun _ => w)) (w.scale * t) (J.rescale (ratio w)) =
      w.scale * buy a t J := by
  choose g hg using (clearPlan U R).sub_surjective X
  have e : (fun x => (clearPlan U R).sub X (g x)) = id := funext hg
  have h₁ := (ha.tendsto_buy J g (tendsto_const_nhds (x := t))).const_mul w.scale
  have h₂ := (ha.move (tendsto_const_nhds (x := w))).tendsto_buy
    (J.rescale (ratio w)) g (tendsto_const_nhds (x := w.scale * t))
  rw [e, CutTilt.refMap_id] at h₁ h₂
  refine tendsto_nhds_unique h₂ (h₁.congr fun i => ?_)
  have d := OnClock.cap (a.k i) w (a.c i + t) (J.refMap fun x => g x i)
  rw [mul_add] at d
  rw [← CutTilt.refMap_rescale] at d
  simp only [natFee, ← CutTilt.refMap_comp] at d
  exact d.symm

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
