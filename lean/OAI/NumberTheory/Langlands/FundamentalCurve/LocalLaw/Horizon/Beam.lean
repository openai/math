module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.WaveOps

/-!
# Triangles in the positive sector

Beam is the angular average of the adjusted wave. For three
increasing radii it satisfies the rods triangle inequality using
tubes at unit prices. Only the ordered triangle is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open _root_.MeasureTheory Kernel
open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

variable {E : Experiments D} {F : RealField D G} {c : ℝ → G} {d : UDual G → ℝ}

open scoped ENNReal Pointwise

private lemma unit_triangle (h : F.kernel.Good E) (x y z) :
    MassTriangle off off off (F.kernel.S 1 1 x y) (F.kernel.S 1 1 y z) (F.kernel.S 1 1 x z) := by
  let p : Fin 3 → ℝ := fun _ => 1
  let g : Fin 3 → G := ![x,y,z]
  have hp : ∀ i, 0 < p i := fun _ => zero_lt_one
  have A := h.ord.good p hp
  obtain ⟨v,hv⟩ := (h.calls p hp).realize (h.cread p hp) A.continuous (full_haar _) g
  have e (i j) (n : i ≠ j) : F.kernel.S 1 1 (g i) (g j) = (E.atPrice p).S i j v :=
    (h.loc zero_lt_one zero_lt_one ..).ext (A.local_edge n v) (isOpen_allowed ..)
      (fun f hf => hv ⟨i,j,f,n,hf⟩)
  have tri := A.triangle 0 1 2 v
  rw [← e, ← e, ← e,addresses_eq,addresses_eq,addresses_eq,
    show p = fun _ => 1 from rfl, allowed_one] at tri <;> try decide
  exact tri

namespace Sector

variable (S : Sector D)
lemma stream_triangle (h : F.kernel.Good E) (x y z) {a b s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) :
    min (s * S.stream F x y a) (Real.exp a * (t * S.stream F y z b)) ≤
      (s+t) * S.stream F x z (a+b) := by
  have l₁ := S.tube_limit F x y ha hs
  have l₂ := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (Real.exp a))
    (S.tube_limit F y z hb ht) (Or.inr ENNReal.ofReal_ne_top)
  have l₃ := S.tube_limit F x z (add_pos ha hb) (add_pos hs ht)
  apply le_of_mul_le_mul_left _ S.pos
  rw [mul_min_of_nonneg _ _ S.pos.le,mul_left_comm _ s,
    mul_left_comm _ (Real.exp a),mul_left_comm _ t,mul_left_comm _ (s+t)]
  have r := mul_pos (add_pos hs ht) (mul_pos S.pos (S.stream_pos F x z (add_pos ha hb)))
  rw [← ENNReal.ofReal_le_ofReal_iff r.le, ENNReal.ofReal_min,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_of_tendsto_of_tendsto' (l₁.min l₂) l₃ (fun w => ?_)
  have bnd (g) (hg : g ∈ S.tube a (w*s)) : Real.exp a ≤ scale g :=
    Real.exp_le_exp.mpr hg.1.1
  have sub := S.tube_mul a b (w*s) (w*t)
  rw [← mul_add] at sub
  have tri := unit_triangle h x y z (S.compact ..) (S.sub ha _)
    (S.compact ..) (S.sub hb _) (sub.trans (S.sub (add_pos ha hb) _)) _ bnd
  simp only [div_eq_mul_inv]
  rw [← mul_assoc, ← min_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_left (tri.trans (measure_mono sub)) _

def beam (F : RealField D G) (c : ℝ → G) (t : ℝ) (x : G) :=
  S.mean.expect fun l => ray F c l t x

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma beam_stream (t : ℝ) (x y : G) :
    S.beam F c t (c t * (y⁻¹*x)) = S.stream F x y t :=
  S.mean.congr fun l => by
    rw [ray,← mul_assoc]
    conv_rhs => rw [← tap_gauge F (c t * y⁻¹),inv_mul_cancel_right]

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma beam_pos {t} (ht : 0 < t) (x) : 0 < S.beam F c t x := by
  simpa [← S.beam_stream (c:=c)] using S.stream_pos F x (c t) ht

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma beam_far (F : RealField D G) (c) (x : ℝ → G) :
    Tendsto (fun t => S.beam F c t (x t)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0,ray_far F c (half_pos he)] with t ht b
  have r := S.mean.abs_le (((continuous_ray_angle ht.ne').comp
    (continuous_id.prodMk (continuous_const (y:=x t)))).sub continuous_const)
    (fun l => b l (x t))
  simpa [Function.comp_def,Pi.sub_def,Mean.expect_sub,beam,Real.dist_eq] using r.trans_lt (half_lt_self he)

lemma beam_triangle (h : Model E F c d) {s t u} (hs : s < t) (ht : t < u) (x y z) :
    rod (S.beam F c) s u x z ≤ rod (S.beam F c) s t x y + rod (S.beam F c) t u y z := by
  have a := sub_pos.mpr ht
  have b := sub_pos.mpr hs
  have eq (t u) (z y) :
      S.stream F ((c u)⁻¹*z) ((c t)⁻¹*y) (u-t) = S.beam F c (u-t) (y⁻¹*z) := by
    rw [← S.beam_stream (c:=c), mul_inv_rev,inv_inv,
      ← mul_assoc, ← mul_assoc _ _ (c t),h.phase.central _ y⁻¹,mul_assoc _ _ (c t),
      ← h.phase.add, sub_add_cancel,mul_assoc, mul_inv_cancel_left]
  have Y := S.beam_pos (F:=F) (c:=c) a (y⁻¹*z)
  have X := S.beam_pos (F:=F) (c:=c) b (x⁻¹*y)
  have r := S.stream_triangle ⟨h.presents,h.ordinary⟩
    ((c u)⁻¹*z) ((c t)⁻¹*y) ((c s)⁻¹*x) a b
    (div_pos (Real.exp_pos u) Y) (div_pos (Real.exp_pos t) X)
  rw [sub_add_sub_cancel,eq,eq,eq,div_mul_cancel₀ _ Y.ne',div_mul_cancel₀ _ X.ne',
     ← Real.exp_add,sub_add_cancel,min_self] at r
  unfold rod
  rw [add_comm]
  exact (div_le_iff₀ (S.beam_pos (sub_pos.mpr (hs.trans ht)) _)).mpr r

lemma beam_lower (h : Model E F c d) {s t} (hs : s < t) (x y) :
    Real.exp t - Real.exp s ≤ rod (S.beam F c) s t x y := by
  have l t z : Tendsto (fun u => rod (S.beam F c) u t 1 z) atBot (𝓝 (Real.exp t)) := by
    have lt : Tendsto (fun u => t-u) atBot atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
    simpa [rod,Function.comp_def] using! (tendsto_const_nhds (x:=Real.exp t)).div
      ((S.beam_far F c (fun _ => z)).comp lt) one_ne_zero
  refine sub_le_iff_le_add'.mpr (le_of_tendsto_of_tendsto (l t y)
    ((l s x).add tendsto_const_nhds) ?_)
  filter_upwards [eventually_lt_atBot s] with u hu using S.beam_triangle h hu hs 1 x y

lemma beam_half (h : Model E F c d) {t} (ht : 0 < t) :
    S.weight * S.beam F c t (c t) = halfDensity t := by
  simpa [← S.beam_stream (c:=c)] using S.stream_diagonal F 1 (h.diagonal 1) ht

lemma weight_eq (h : Model E F c d) : S.weight = 1 / 2 := by
  have t : Tendsto halfDensity atTop (𝓝 (1 / 2)) := by
    have l := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def] using! (tendsto_const_nhds (x:=(1:ℝ))).div
      ((tendsto_const_nhds (x:=2)).mul ((tendsto_const_nhds (x:=1)).sub l))
      (by norm_num)
  rw [← mul_one S.weight]
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.mul (S.beam_far F c c)) t ?_
  filter_upwards [eventually_gt_atTop 0] with _ ht using S.beam_half h ht

lemma beam_max (h : Model E F c d) {t} (ht : 0 < t) :
    S.beam F c t (c t) = (1 - Real.exp (-t))⁻¹ := by
  have e := S.beam_half h ht
  rw [halfDensity,S.weight_eq h,one_div,one_div,mul_inv] at e
  exact mul_left_cancel₀ (by norm_num) e

lemma beam_rods (h : Model E F c d)
    (sym : ∀ t, 0 < t → ∀ l g, ray F c l t g = ray F c l⁻¹ t g⁻¹) :
    Rods (S.beam F c) := by
  refine ⟨S.beam_lower h,?_,S.beam_triangle h⟩
  intro s t hs x
  refine le_antisymm ?_ (S.beam_lower h hs x x)
  let m := (s+t)/2
  let y := x * c (m-s)
  have hm : s < m := by unfold m; linarith
  have ht : m < t := by unfold m; linarith
  have symm : S.beam F c (t-m) (y⁻¹*x) = S.beam F c (t-m) (c (t-m)) := by
    rw [show y⁻¹*x = (c (t-m))⁻¹ by rw [show t-m=m-s by unfold m;ring];simp [y]]
    have n := sub_pos.mpr ht
    unfold beam
    rw [← S.inv (f:=fun l => ray F c l (t-m) (c (t-m))⁻¹)
      (((continuous_ray_angle n.ne').comp (continuous_id.prodMk continuous_const)))]
    exact S.mean.congr fun l => (sym _ n _ _).symm
  have e (a b) (h : a < b) :
      Real.exp b / S.beam F c (b-a) (c (b-a)) = Real.exp b - Real.exp a := by
    rw [S.beam_max ‹Model ..› (sub_pos.mpr h), div_inv_eq_mul,mul_sub,mul_one,
      ← Real.exp_add,show b+-(b-a)=a by ring]
  refine (S.beam_triangle h hm ht x y x).trans_eq ?_
  unfold rod
  rw [symm,show x⁻¹*y = _ from inv_mul_cancel_left _ (c (m-s)),e s m hm,e m t ht]
  ring

lemma beam_wave [T2Space G] (h : Model E F c d) :
    Wave (F.kernel.twist c).Wide d (aliasSet F) (S.beam F c) :=
  wave_expect _ h.wave (fun _ ht => continuous_ray_angle ht.ne')

end Sector

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
