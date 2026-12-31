module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera
public import OAI.NumberTheory.Langlands.LMS.Stage.Output
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Reading the new exposures at the stage -/

public section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera

open EN Lab _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {L : I → LMS C} {base : I} {q : Signals n L base} {K : LabelKit}
  {b : Beacon q} {F : SGFun K.groupoid (Row.core C)} {area : ℝ}
  (M : Camera b F area)
  [JTheory.{0}]

private lemma by_metric (a : Lab K) (p : RefSite I)
    (x : M.S.sys p (F.row a))
    (eq : ∀ t, dist x (M.S.sun p (M.needle (F.row a) t)) ^ 2 +
        dist x (M.S.sun p (M.needle (F.row a) (-t))) ^ 2 =
      2 * dist x 0 ^ 2 + 2 * t ^ 2 * dist (M.needle (F.row a) 1) 0 ^ 2) :
    M.anchor.Parallel p (A := a) x := by
  let A := F.row a
  have same : dist (M.needle A (-1)) 0 = dist (M.needle A 1) 0 := by
    have r := M.anchor.line .gen a (-1) 0
    rw [M.anchor.zero, M.S.sun_gen, M.S.sun_gen] at r
    simpa using r
  have J (z : M.S.G A) : M.S.J p z x = (M.S.sun p).J z x :=
    ((M.S.sun p).laws.J_eq z x).symm
  change M.S.J p (M.needle A 1) x + M.S.J p (M.needle A (-1)) x = 0
  rw [J, J]
  have lim : Tendsto (fun t => -(2 * dist x 0 ^ 2) / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  refine tendsto_nhds_unique (((M.S.sun p).laws.J_seq _ _).add ((M.S.sun p).laws.J_seq _ _))
    (lim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [M.needle_scale _ _ ht, M.needle_scale _ _ ht, mul_one, mul_neg_one,
    same, dist_comm (M.S.sun p (M.needle A t)) x, dist_comm (M.S.sun p (M.needle A (-t))) x,
    ← add_div]
  congr 1
  linarith only [eq t]

lemma local_admit (a : Lab K) (i)
    {x : L i (F.row a)} (hx : (L i).Centered x) (s) :
    M.anchor.Admit (.loc i) (A := a) (M.exposeLine i x s) := by
  refine ⟨resize_ct (M.ruler.loc i) (M.W.centered (.loc i) hx _),
    M.by_metric a (.loc i) _ fun t => ?_⟩
  let path := M.W.path (.loc i) (F.row a)
  have speed : dist (M.P.D (F.row a)) 0 = dist (path 1) 0 := by
    change _ = dist (M.W.path _ _ 1) 0
    rw [← M.r.at_point, Solar.dist_zero, M.r.norm_one]
  rw [M.S.sun_loc, M.S.sun_loc, M.shade, M.shade, exposeLine,
    (M.ruler.loc i).dist_eq, (M.ruler.loc i).dist_eq,
    (M.ruler.loc i).dist_zero, Section.zero_apply, M.unit, speed,
    mul_pow, mul_pow, ← mul_add, M.W.parallel_dist]
  unfold path
  ring

private lemma gen_admit (a : Lab K) (y : M.E.G (F.row a))
    (center : M.E.G.Centered y)
    (h : ∀ r : ℝ, 0 ≤ r →
      ∃ x, M.E.r .gen (dilate r y) = M.W.w .gen x 0) :
    M.anchor.Admit .gen (A := a) (M.ruler.gen y) := by
  refine ⟨resize_ct M.ruler.gen center,
    M.by_metric a .gen _ fun t => ?_⟩
  rw [M.S.sun_gen, M.S.sun_gen]
  unfold needle
  rw [M.ruler.gen.dist_eq, M.ruler.gen.dist_eq, M.ruler.gen.dist_zero, M.ruler.gen.dist_zero,
    Section.zero_apply, mul_pow, mul_pow, ← mul_add, M.r.parallel h]
  ring

lemma raw [HaveHeight.{0,0}] (a : Lab K) {x : Trace L (F.row a)} {c}
    (hx : q.cap x c) (flat : b.Flat x) (hz : rk (x base 1) = 0) :
    ∃ z : M.S.G (F.row a), M.S.ht.h z ≤ ↑(c / area) ∧
      (∀ t : ℝ, 0 ≤ t → M.anchor.Admit .gen (A := a) (dilate t z)) ∧
      ∀ (i) (t), 0 ≤ t → M.S.R i (dilate t z) = M.exposeLine i (x i t) 0 := by
  obtain ⟨u, low, uc, sector, ru⟩ := M.P.lift hx flat hz
  obtain ⟨y, cheap, ry⟩ := M.r.carry uc sector low
  refine ⟨M.ruler.gen y, ?_, ?_, ?_⟩
  · rw [Height.h, EReal.neg_le, ← EReal.coe_neg, show -(c / area) = area⁻¹ * -c by ring,
      ← M.scale, EReal.coe_mul, EReal.coe_neg, M.ruler.d]
    exact mul_le_mul_of_nonneg_left (EReal.neg_le.mpr cheap)
      (EReal.coe_nonneg.mpr (sq_nonneg _))
  · intro t ht
    rw [← M.dil _ ht]
    apply M.gen_admit
    · rw [← (M.E.r .gen).centered_iff, ry .gen ht]
      exact M.W.centered .gen (uc.dilate t) _
    · intro r hr
      rw [dilate_dilate _ hr ht]
      exact ⟨_, ry .gen (mul_nonneg hr ht)⟩
  · intro i t ht
    rw [← M.dil _ ht, ← M.ruler.solar]
    change M.ruler.loc i (M.E.r (.loc i) (dilate t y)) = _
    rw [ry (.loc i) ht, Stage.sun_loc, ru i t ht]
    rfl

end OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera
