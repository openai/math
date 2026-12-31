module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Returns
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Optical signals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.Filter LMS Topology

-- TEMP next projection via CAT0BusemannCocycles.
def QB : Prop := ∀ {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X] {f : ℝ → X},
  IsGeoRay f → ∀ z : X, ∃ b : ℝ, Tendsto
    (fun t => (dist z (f t)^2 - t^2 * dist (f 1) (f 0)^2)/(2*t)) atTop (𝓝 b)

variable {R V : Type} [CommRing R] {O : Office R V} {A B : Row Wires}
variable {a b : ℝ → Ticket R A} {v w c d : ℝ} {x y : Trace O.sys A} {r s t u : ℝ}

namespace Emits

variable (h : Emits x a v c)
include h

lemma start (j) : x j 0 = 0 := by
  rw [h.eq _ _ le_rfl, zero_mul, shift_zero, h.route.start]

lemma pair (g : Emits y b w d) (j) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x j s) (y j t)^2 =
      dist ((a s).pt (O j)) ((b t).pt (O j))^2 + (s*c-t*d)^2 := by
  rw [h.eq _ _ hs, g.eq _ _ ht, BTMetric.dist_shift_left_sq,
    BTMetric.dist_shift_right_sq, rk_shift,
    (h.route.sound hs).rank, (g.route.sound ht).rank, LMS.mass]
  ring

lemma scale (j) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x j s) (x j t)^2 = (s-t)^2 * (v+c^2) := by
  rw [h.pair h _ hs ht, h.route.scale j hs ht]
  ring

lemma unit (j) : dist (x j 1) 0 ^ 2 = v+c^2 := by
  simpa [h.start] using h.scale j zero_le_one le_rfl

lemma speed (i j) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x i s) (x i t) = |s - t| * dist (x j 1) 0 := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, h.unit, sq_abs, h.scale i hs ht]

lemma ray (j) : IsGeoRay (x j) := by
  intro s t hs ht
  rw [h.start, h.speed j j hs ht]

lemma pull (j) (hs : 0 ≤ s) (hu : 0 ≤ u) (hone : u ≤ 1) :
    x j (u*s) = interp 0 (x j s) u := by
  simpa only [h.start, mul_zero, zero_add] using
    ((h.ray j).interp le_rfl hs hu hone).symm

variable [ThreadAPI]

lemma dominated (g : Emits y b w d) (j) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x j s) (y j t) ≤ dist (x O.base s) (y O.base t) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,
    h.pair g _ hs ht, h.pair g _ hs ht]
  gcongr
  exact Office.dom_pt (h.route.sound hs) (g.route.sound ht) j

variable [HomogeneityAPI]

lemma origin (hs : 0 ≤ s) :
    ∃ z : O.star.T.Raw A, z.Good ∧ z.Anchored ∧ x O.base s = O.star.M.pt z :=
  have good := (h.route.sound hs).good O.base
  ⟨_, good.shift (s*c), (h.route.anchored hs).shift _, by
    rw [h.eq _ _ hs, Model.pt_shift _ good]
    rfl⟩

lemma homogeneous (g : Emits y b w d) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (x O.base (u*s)) (y O.base (u*t)) =
      u * dist (x O.base s) (y O.base t) := by
  have one {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hone : u ≤ 1) :
      dist (x O.base (u*s)) (y O.base (u*t)) = u * dist (x O.base s) (y O.base t) := by
    obtain ⟨_, xs, xa, xe⟩ := h.origin hs
    obtain ⟨_, ys, ya, ye⟩ := g.origin ht
    rw [h.pull _ hs hu hone, g.pull _ ht hu hone, xe, ye]
    exact O.star.M.homogeneous O.single O.hom xs ys xa ya hu hone
  rcases le_or_gt u 1 with e|e
  · exact one hs ht hu e
  · have nz := (zero_lt_one.trans e).ne'
    have j := one (mul_nonneg hu hs) (mul_nonneg hu ht) (inv_nonneg.mpr hu)
      (inv_le_one_of_one_le₀ e.le)
    rw [inv_mul_cancel_left₀ nz, inv_mul_cancel_left₀ nz] at j
    rw [j, mul_inv_cancel_left₀ nz]

end Emits

namespace Emits

lemma follows (qb : QB) (h : Emits x a v c) (g : Emits y b w d) (j) :
    Tendsto (strike O (b 1) a v j) atTop (𝓝 (x.b j (y j 1) + c*d)) := by
  obtain ⟨p, hp⟩ := qb (h.ray j) (y j 1)
  rw [h.start] at hp
  rw [Trace.b, hp.limUnder_eq]
  have he : Tendsto (fun t : ℝ => d^2/(2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hc := (hp.add_const (c*d)).sub he
  rw [sub_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [g.pair h _ zero_le_one ht.le, h.unit, strike]
  field_simp
  ring

lemma budget [ChargeAPI] (qb : QB) (h : Emits x a v c) (g : Emits y b w d)
    {k} (harvest : Harvest O a v k) (test : Pass O (b 1).dn) (s : Finset V) :
    ∃ s' : Finset V, s ⊆ s' ∧
      ∑ j ∈ s', O.wt j * (x.b O.base (y O.base 1) - x.b j (y j 1)) ≤ k := by
  classical
  have lim := h.follows qb g
  have le := ChargeAPI.charge h.route.nonneg (g.route.sound zero_le_one)
    (fun _ hl => h.route.sound hl.le) test harvest lim
  simp only [add_sub_add_right_eq_sub] at le
  refine ⟨s ∪ O.marked, Finset.subset_union_left, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s))]
  · exact le
  intro j _ hj
  have clone : strike O (b 1) a v j = strike O (b 1) a v O.base := by
    unfold strike
    rw [O.clone j hj]
  have h := lim j
  rw [clone] at h
  rw [add_right_cancel (tendsto_nhds_unique h (lim O.base)), sub_self, mul_zero]

end Emits

variable [ThreadAPI] [HomogeneityAPI] [CenterAPI.{0}]

section
variable {b' : ℝ → Ticket R B} {y' : Trace O.sys B}

lemma Route.mul (h : Route O a v) (g : Route O b' w) :
    Route O (fun t => (a t).mul (b' t)) (v + w) := by
  have eq (j) {t : ℝ} (ht : 0 ≤ t) :
      ((a t).mul (b' t)).pt (O j) = (O.sys j).mul ((a t).pt (O j)) ((b' t).pt (O j)) := by
    rw [Ticket.pt, Ticket.play_mul, Model.pt_mul _ ((h.sound ht).good j)
      ((g.sound ht).good j)]
    rfl
  refine ⟨fun {t} ht => ⟨fun j => ?_, fun j => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Ticket.play_mul]
    exact ((h.sound ht).good j).mul ((g.sound ht).good j)
  · rw [eq j ht, LMS.rk_mul, (h.sound ht).rank, (g.sound ht).rank, add_zero]
  · intro t ht
    rw [Ticket.play_mul]
    exact (h.anchored ht).mul (g.anchored ht)
  · intro j t ht
    rw [eq j ht]
    exact (cen _).mul (h.centered j ht) (g.centered j ht)
  · intro j
    rw [eq j le_rfl, h.start, g.start, LMS.mul_zero_zero]
  · intro j s t hs ht
    rw [eq j hs, eq j ht,
      (cen _).dist_mul_sq (h.centered j hs) (h.centered j ht)
        (g.centered j hs) (g.centered j ht),
      h.scale j hs ht, g.scale j hs ht, mul_add]

lemma Emits.mul (h : Emits x a v c) (g : Emits y' b' w d) :
    Emits (fun j t => (O.sys j).mul (x j t) (y' j t))
      (fun t => (a t).mul (b' t)) (v+w) (c+d) where
  route := h.route.mul g.route
  eq j t ht := by
    unfold Ticket.pt
    rw [h.eq j t ht, g.eq j t ht, Ticket.play_mul, LMS.shift_mul_shift, mul_add,
      Model.pt_mul _ ((h.route.sound ht).good j) ((g.route.sound ht).good j)]
    rfl

end

variable [JointAPI] [TestRouteAPI] [ChargeAPI]

private def signals (qb : QB) (O : Office R V) : Signals O.wt O.sys O.base where
  cap x k := ∃ a v c, Emits x a v c ∧ Harvest O a v k
  pure := O.star.M.pure O.single
  split m := by
    obtain ⟨_,_,_,h,ha,_⟩ := TestRouteAPI.test O m
    exact ⟨_,_,_,h,ha⟩
  tensor := by
    rintro _ _ _ _ _ _ ⟨_,_,_,h,ha⟩ ⟨_,_,_,g,ga⟩
    exact ⟨_,_,_, h.mul g, JointAPI.mul ha ga⟩
  start hx i := by
    obtain ⟨_,_,_,h,_⟩ := hx
    exact h.start i
  speed hx i _ _ hs ht := by
    obtain ⟨_,_,_,h,_⟩ := hx
    exact h.speed _ _ hs ht
  dominated hx m i _ ht := by
    obtain ⟨_,_,_,h,_⟩ := hx
    obtain ⟨_,_,_,g,_⟩ := TestRouteAPI.test O m
    simpa [Test.trace] using h.dominated g i ht zero_le_one
  homogeneous hx m _ _ hs ht := by
    obtain ⟨_,_,_,h,_⟩ := hx
    obtain ⟨_,_,_,g,_⟩ := TestRouteAPI.test O m
    simpa [Test.trace] using h.homogeneous g ht zero_le_one hs
  budget hx m s := by
    obtain ⟨_,_,_,h,ha⟩ := hx
    obtain ⟨_,_,_,g,_,p⟩ := TestRouteAPI.test O m
    simpa [Test.trace] using h.budget qb g ha p s

theorem optics_proof (qb : QB) : OpticsAPI where
  optics O := by
    refine ⟨signals qb O, ?_⟩
    intro _ x y v _ hy h eq
    refine ⟨y,v,0, ⟨hy, ?_⟩, h⟩
    intro j t ht
    rw [mul_zero, shift_zero, eq j t ht]

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
