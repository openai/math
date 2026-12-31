module

import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Selling proofs

This part uses the asymptotic isometry at finite height, encapsulated
for the moment together with the elementary J bounds in `Secure`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open EN _root_.Filter Topology

variable {K : LabelKit} {V : Type}

public structure Secure (W : World K V) : Prop where
  far {A : Lab K} {x y : State W.gen A} (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤)
      {v} (hv : 0 < W.wt v) :
    Tendsto (fun t => dist (W.sun v (dilate t x)) (W.sun v (dilate t y)) / t)
      atTop (𝓝 (dist x y))
  own {A : Lab K} (v) (x : State W.gen A) {t : ℝ} (ht : 0 ≤ t) :
    (W.sun v).J x (W.sun v (dilate t x)) = t * dist x 0 ^ 2
  bound {A : Lab K} (v) (x : State W.gen A) (z) :
    (W.sun v).J x z ≤ dist x 0 * dist z 0

namespace Secure

open Langlands

variable {W : World K V} {A B : Lab K} {p : Probes W} {f g : Frame W A}
  {a b : ℝ} {x y : State W.gen A}
  (h : Secure W)

include h

lemma dist_of_linear (hx : p.Ships f a x) (hy : p.Ships g b y)
    (hl : p.Linear f g) {v} (hv : p.atPlace v) :
    dist x y = dist (f v 1) (g v 1) := by
  refine tendsto_nhds_unique
    (h.far ((hx.cost.trans_lt (EReal.coe_lt_top _)).ne)
      ((hy.cost.trans_lt (EReal.coe_lt_top _)).ne) (p.pos hv)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hx.at_probe v hv ht.le, hy.at_probe v hv ht.le,
    hl v hv ht.le, mul_div_cancel_left₀ _ ht.ne']

lemma unique (hx : p.Ships f a x) (hy : p.Ships f b y) : x = y := by
  obtain ⟨v,hv⟩ := p.has
  have hl : p.Linear f f := by intro _ _ _ _; simp
  rw [← dist_eq_zero, h.dist_of_linear hx hy hl hv, dist_self]

variable [GoodWorld W]

omit h in
lemma add_cost (hx : W.height x ≤ ↑a) (hy : W.height y ≤ ↑b) :
    W.height (coneAdd x y) ≤ ↑(a + b : ℝ) := by
  have convex : EGeoConvex (fun x : State W.gen A => W.height x) := by
    simpa [EGeoConvex, baseCost] using
      (WorldLaw.convex (W := W) A ∅ (fun _ => 0))
  rw [coneAdd, WorldLaw.height_hom _ (by norm_num)]
  calc
    _ ≤ (↑(2 : ℝ) : EReal) * ↑((1 - 1/2) * a + 1/2 * b : ℝ) :=
      mul_le_mul_of_nonneg_left (convex hx hy (by norm_num) (by norm_num))
        (by norm_num)
    _ = _ := by rw [← EReal.coe_mul]; congr 1; ring

lemma add (hx : p.Ships f a x) (hy : p.Ships g b y)
    (hl : p.Linear f g) {r : Frame W A}
    (hr : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t →
      interp (f v (2*t)) (g v (2*t)) (1/2) = r v t) :
    p.Ships r (a+b) (coneAdd x y) := by
  refine ⟨add_cost hx.cost hy.cost, ?_⟩
  intro v hv t ht
  have ht' : 0 ≤ 2*t := by positivity
  rw [← hr v hv ht, coneAdd, dilate_dilate _ ht (by norm_num), mul_comm t, dilate_interp]
  apply eq_interp (by norm_num) (by norm_num)
  · rw [hl v hv ht', ← h.dist_of_linear hx hy hl hv, ← hx.at_probe v hv ht']
    exact (W.sun v).dist_le _ _ |>.trans_eq (by
      rw [dist_interp_left _ _ (by norm_num) (by norm_num), dist_dilate _ _ ht'])
  · rw [hl v hv ht', ← h.dist_of_linear hx hy hl hv, ← hy.at_probe v hv ht']
    exact (W.sun v).dist_le _ _ |>.trans_eq (by
      rw [dist_interp_right _ _ (by norm_num) (by norm_num), dist_dilate _ _ ht'])

lemma limit {fs : ℕ → Frame W A} (hf : ∀ n, p.Sold (fs n) a)
    (hl : ∀ i j, p.Linear (fs i) (fs j))
    (hr : ∀ v, p.atPlace v → ∀ {t}, 0 ≤ t →
      Tendsto (fun i => fs i v t) atTop (𝓝 (f v t))) :
    p.Sold f a := by
  choose z hz using hf
  have c : CauchySeq z := by
    obtain ⟨v,hv⟩ := p.has
    rw [Metric.cauchySeq_iff]
    simp_rw [h.dist_of_linear (hx := hz _) (hy := hz _) (hl := hl _ _) hv]
    exact Metric.cauchySeq_iff.mp (hr v hv zero_le_one).cauchySeq
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨u, ?_, ?_⟩
  · exact ((WorldLaw.height_lsc A).isClosed_preimage _).mem_of_tendsto hu
      (Eventually.of_forall fun n => (hz n).cost)
  · intro v hv t ht
    have lip : LipschitzWith 1 (fun x : State W.gen A => W.sun v x) :=
      .of_dist_le_mul fun x y => by simpa using (W.sun v).dist_le x y
    refine tendsto_nhds_unique ?_ (hr v hv ht)
    exact ((lip.continuous.tendsto _).comp (tendsto_const_nhds.dilate hu)).congr'
      (Eventually.of_forall fun n => (hz n).at_probe v hv ht)

omit h in
lemma pad (A B : Lab K) (p : Probes W) :
    p.Sold (A := A.prod B) (fun v t => 0 ⊗ₑ anchor (W.loc v) B t) 0 := by
  refine ⟨0 ⊗ₑ anchor W.gen B 1, ?_, ?_⟩
  · rw [WorldLaw.height_tens, anchor, WorldLaw.height_warm]
    simp [WorldLaw.height_zero]
  · intro v _ t ht
    have hz (C : Lab K) : W.sun v (0 : State W.gen C) = 0 := by
      simpa using (W.sun v).norm (0 : State W.gen C)
    rw [dilate_tens, dilate_zero, dilate_anchor _ _ _ ht, mul_one,
      (W.sun v).map_tens, hz, anchor, (W.sun v).map_warm, hz]
    rfl

lemma test {x : State W.gen (A.prod B)} (hx : W.height x ≤ ↑a)
    {v : V} (hv : 0 < W.wt v) {t : ℝ} (ht : 0 ≤ t)
    (hz : IsSplit (W.sun v (dilate t x))) :
    W.wt v * t * ((dist x 0)^2 - dist (splitProj x) 0 * dist x 0) ≤ a := by
  classical
  let z (i : V) := if i = v then W.sun i (dilate t x) else 0
  have hzi (i) : IsSplit (z i) := by
    by_cases e : i = v
    · subst i; simpa [z] using hz
    · simpa [z, e] using isSplit_zero (W.loc i) A B
  have comp := SplitCost.le {v} z hzi x
  unfold World.localCost baseCost at comp
  rw [Finset.sum_singleton, Finset.sum_singleton] at comp
  have zv : z v = W.sun v (dilate t x) := ite_eq_left rfl
  let j := (W.sun v).J (splitProj x) (W.sun v (dilate t x))
  have hj : j ≤ dist (splitProj x) 0 * (t * dist x 0) := by
    apply (h.bound v _ _).trans_eq
    rw [(W.sun v).norm, dist_dilate_zero _ ht]

  rw [zv] at comp
  change W.height (splitProj x) - ↑(W.wt v * j : ℝ) ≤
    W.height x - ↑(W.wt v * (W.sun v).J x _ : ℝ) at comp
  rw [h.own v x ht] at comp
  have step : 0 - W.wt v * j ≤ a - W.wt v * (t * dist x 0 ^ 2) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_sub, EReal.coe_zero]
    exact (EReal.sub_le_sub (WorldLaw.height_nonneg _) le_rfl).trans
      (comp.trans (EReal.sub_le_sub hx le_rfl))
  linarith [mul_le_mul_of_nonneg_left hj hv.le]

/-- Descent of splitting from one probe along the entire ray. -/
lemma split {x : State W.gen (A.prod B)} (hx : W.height x ≤ ↑a)
    {v : V} (hv : 0 < W.wt v)
    (hz : ∀ t : ℝ, 0 ≤ t → IsSplit (W.sun v (dilate t x))) :
    IsSplit x := by
  have le : dist x 0 ≤ dist (splitProj x) 0 := by
    by_contra! he
    have hs := mul_pos (sub_pos.mpr he) (dist_nonneg.trans_lt he)
    let u := max 0 (a + 1)
    let t := u / W.wt v / ((dist x 0 - dist (splitProj x) 0) * dist x 0)
    have ht : 0 ≤ t := by unfold t; positivity
    have ha : a + 1 ≤ a := calc
      _ ≤ u := le_max_right ..
      _ = W.wt v * t * ((dist x 0)^2 - dist (splitProj x) 0 * dist x 0) := by
        rw [sq, ← sub_mul, mul_assoc]
        unfold t; rw [div_mul_cancel₀ _ hs.ne', mul_div_cancel₀ _ hv.ne']
      _ ≤ _ := h.test hx hv ht (hz t ht)
    linarith
  have key := splitProj_obtuse x (isSplit_zero W.gen A B)
  have eq : x = splitProj x := by
    apply dist_eq_zero.mp
    nlinarith [pow_le_pow_left₀ dist_nonneg le 2]
  rw [eq]; exact isSplit_splitProj _

lemma left {g : Frame W B}
    (hf : p.Sold (fun v t => f v t ⊗ₑ g v t) a) : p.Sold f a := by
  obtain ⟨x,hx,e⟩ := hf
  obtain ⟨v,hv⟩ := p.has
  obtain ⟨y,z,rfl⟩ := h.split hx (p.pos hv) fun t ht => ⟨_,_,e v hv ht⟩
  refine ⟨y, ?_, ?_⟩
  · rw [WorldLaw.height_tens] at hx
    exact le_trans (le_add_of_nonneg_right (WorldLaw.height_nonneg _)) hx
  · intro i hi t ht
    have e' := e i hi ht
    rw [dilate_tens, (W.sun i).map_tens] at e'
    simpa using congrArg (fun x => (EN.split x).1) e'

public theorem trading : Trading W where
  unique := h.unique
  add := h.add
  limit := fun hf hl _ hr => h.limit hf hl hr
  pad := pad
  left := h.left

end Secure

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
