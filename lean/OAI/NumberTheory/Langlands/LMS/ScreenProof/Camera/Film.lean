module

public import OAI.NumberTheory.Langlands.LMS.HaveScreen.ScreenAPI
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera
import OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera.Exposure
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Beam after extension -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera

open EN Lab _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {L : I → LMS C} {base : I} {q : Signals n L base} {K : LabelKit}
  {b : Beacon q} {F : SGFun K.groupoid (Row.core C)} {area : ℝ}
  [JTheory.{0}]
  (M : Camera b F area)
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}
  {j : M.S.Jump T} (O : Stage.Output j M.anchor)

private def view (i) (a : Lab K) (x : L i (F.row a)) (t : ℝ) : State (O.W.loc i) a :=
  O.seed (.loc i) (M.exposeLine i x t)

private lemma dist_view (i) (a : Lab K) (x y : L i (F.row a))
    (hx : (L i).Centered x) (hy : (L i).Centered y) (s t : ℝ) :
    dist (M.view O i a x s) (M.view O i a y t) =
      M.k * dist (M.W.w (.loc i) x s) (M.W.w (.loc i) y t) :=
  (O.dist_seed _ (M.local_admit a i hx _) (M.local_admit a i hy _)).trans
    ((M.ruler.loc i).dist_eq ..)

private lemma axis_view (i) (a : Lab K) (t : ℝ) :
    M.view O i a 0 t = warm 0 t := by
  have eq := O.seed_anchor (.loc i) a t
  change O.seed (.loc i) (A := a) (M.S.R i (M.needle _ t)) = warm 0 t at eq
  rw [M.shade] at eq
  exact eq

private lemma warm_view (i) (a : Lab K) (x : L i (F.row a)) (hx : (L i).Centered x)
    {t : ℝ} (ht : 0 ≤ t) :
    M.view O i a x t = warm (M.view O i a x 0) t := by
  let v := M.view O i a x
  let w := warm (v 0)
  have hv : IsGeoRay v := by
    apply IsGeoRay.of_dist (M.k * dist (M.P.D (F.row a)) 0)
    intro s u _ _
    unfold v
    rw [M.dist_view O i a _ _ hx hx, M.W.dist_line, mul_left_comm]
  have hw : IsGeoRay w := IsGeoRay.of_dist _ (fun _ _ _ _ => dist_warm_warm_self ..)
  have same : titsEnd v = titsEnd w := by
    refine Axis.Warm.same_end hv hw (K := M.k * dist x 0 + dist 0 (v 0)) ?_
    intro s _
    refine (dist_triangle _ (warm 0 s) _).trans (add_le_add ?_ (dist_warm ..).le)
    unfold v
    rw [← M.axis_view O i a s, M.dist_view O i a _ _ hx (LMS.centered_zero ..)]
    exact mul_le_mul_of_nonneg_left (M.W.bound _ _ _) M.ruler.gen.pos.le
  change v t = w t
  have start : w 0 = v 0 := warm_zero _
  rw [← hv.titsEnd_ray ht, ← hw.titsEnd_ray ht, start, same]

private def beam (i) : Beam F area (L i) (fun A => b.trace A i) (O.W.loc i) where
  area_pos := M.pos
  start A := q.start (b.cap A) i
  speed A {_ _} hs ht := by rw [q.speed (b.cap A) i hs ht, M.P.norm, M.P.norm]
  centered A := M.P.centered i A
  rate a := by
    refine (O.rate (.loc i) a).trans ?_
    change dist (M.needle (F.row a) 1) 0 ^ 2 = _
    rw [M.unit, mul_pow, M.scale, M.P.norm, inv_mul_eq_div]
  wk a x := M.view O i a x 0
  zero a := by rw [M.axis_view, warm_zero]
  act e x hx := by
    unfold view
    rw [← O.seed_act _ e (M.local_admit _ _ hx _)]
    apply congrArg
    unfold exposeLine
    rw [M.W.act, (M.ruler.loc i).map_act]
  mul a b x y hx hy := by
    unfold view
    rw [← O.seed_mul _ (M.local_admit a _ hx _) (M.local_admit b _ hy _)]
    apply congrArg
    unfold exposeLine
    rw [M.W.act, M.W.mul, (M.ruler.loc i).map_act, (M.ruler.loc i).map_mul]
  flows a x hx {t} ht := by
    change M.view O i a (b.flow i x t) 0 = _
    rw [M.P.flow i x ht, ← M.warm_view O i a x hx ht]
    unfold view exposeLine
    rw [M.W.heat _ _ _ ht, add_zero]
  metric a x y hx hy := by
    rw [M.dist_view O i a x y hx hy, mul_pow, M.scale, inv_mul_eq_div]
    apply Tendsto.div_const
    apply Tendsto.pow
    refine (M.W.dist_w (.loc i) x y 0 0).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [add_zero, ← M.P.flow i x ht, ← M.P.flow i y ht]
    rfl

private lemma jensen (hj : j.Preserves) (i) :
    (M.beam O i).Jensen (O.L.loc i) := by
  intro Ω _ J hJ g hg
  obtain ⟨g₀, h₀, ok⟩ := M.W.jensen (.loc i) hJ hg
  obtain ⟨g₁, h₁, r⟩ := M.preserves i hJ h₀
  obtain ⟨g₂, h₂, s⟩ := hj i hJ h₁
  refine ⟨g₂, h₂, ?_⟩
  intro a x hx heat
  have got := s (r (ok hx fun t ht => by
    simp_rw [← M.P.flow i _ ht]
    exact heat t ht))
  have eq : (fun u => (O.L.loc i).map ((M.beam O i).wk a (x u))) =
      fun u => j.map (.loc i) (M.exposeLine i (x u) 0) :=
    funext fun u => O.map_seed _ (M.local_admit a i (hg.centered hx u) _)
  rw [eq]
  exact got

theorem project [HaveHeight.{0,0}] (hj : j.Preserves) :
    ∃ B : b.Screen F area O.W, ∀ i, (B.beam i).Jensen (O.L.loc i) := by
  refine ⟨⟨M.pos, O.L.wt, M.beam O, ?_⟩, M.jensen O hj⟩
  intro a x c hx flat hz
  obtain ⟨z, cheap, admit, read⟩ := M.raw a hx flat hz
  have one := admit 1 zero_le_one
  rw [one_dilate] at one
  refine ⟨O.seed .gen (A := a) z, (O.height_le one).trans cheap, fun i t ht => ?_⟩
  change O.W.sunAt (.loc i) (dilate t (O.seed .gen z)) = M.view O i a (x i t) 0
  rw [← O.seed_dilate t one, ← O.seed_sun (.loc i) (admit t ht),
    M.S.sun_loc, read i t ht]
  rfl

end OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera
