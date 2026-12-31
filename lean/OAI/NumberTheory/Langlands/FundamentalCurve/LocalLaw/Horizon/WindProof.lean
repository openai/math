module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Stage
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.MatLie.Realization
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Angular frame in exponential coordinates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon


open Set Filter Topology LieAlg
open scoped Analysis.Langlands.Frobenius ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G]

private def bch (p : LieAlg G × LieAlg G) := log (exp p.1 * exp p.2)

variable (G) in
private def weather : Belt (Stage G) :=
  fun x => ContinuousLinearMap.pi fun i =>
    (height G i).prod
      ((fderiv ℝ bch (0,(x i).2)).comp ((theta G i).prod 0))

private lemma weather_apply (x u : Stage G) (i) :
    weather G x u i = ((u i).1,fderiv ℝ bch (0,(x i).2) ((u i).2,0)) := rfl

private structure Good (y : LieAlg G) : Prop where
  silk : Silk bch (0,y)
  here : bch (0,y) = y
  act : ∀ᶠ z in 𝓝 0, exp (bch (z,y)) = exp z * exp y

variable [IsMatrixLie G]

private lemma good : ∀ᶠ y : LieAlg G in 𝓝 0, Good y := by
  have k : Silk bch (0 : LieAlg G × LieAlg G) := by
    filter_upwards [contDiffAt_bch (G:=G) |>.eventually (by simp)]
      with p h using h.of_le le_top
  have c : Tendsto (fun y : LieAlg G => (0,y)) (𝓝 0) (𝓝 (0 : LieAlg G × LieAlg G)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [c.eventually k.near,eventually_log_exp,
    tendsto_exp_zero.eventually (eventually_eventually_nhds.mpr eventually_exp_log)] with y a b h
  have t : Tendsto (fun z => exp z * exp y) (𝓝 0) (𝓝 (exp y)) := by
    simpa using tendsto_exp_zero.mul_const (exp y)
  exact ⟨a,by simp [bch,b],t.eventually h⟩

private lemma conditions : ∀ᶠ x : Stage G in 𝓝 0, ∀ i, Good (x i).2 :=
  eventually_all.mpr (fun i =>
    ((theta G i).continuous.tendsto 0).eventually good)

private lemma silk_weather : Silk (weather G) 0 := by
  let s := {x : Stage G | ∀ i, Good (x i).2}
  have m : s ∈ 𝓝 0 := conditions
  have k : ContDiffOn ℝ ∞ (weather G) s := by
    refine contDiffOn_clm_apply.mpr (fun u x h => ContDiffAt.contDiffWithinAt ?_)
    refine contDiffAt_pi.mpr (fun i => ?_)
    simp only [weather_apply]
    refine contDiffAt_const.prodMk ((?_:ContDiffAt ℝ ∞ _ x).clm_apply contDiffAt_const)
    exact (h i).silk.slope.cd.comp x
      (contDiffAt_const.prodMk (theta G i).contDiff.contDiffAt)
  filter_upwards [eventually_eventually_nhds.mpr m] with x h using k.contDiffAt h

private lemma weather_zero (u : Stage G) : weather G 0 u = u := by
  funext i
  rw [weather_apply]
  have e := DFunLike.congr_fun hasFDerivAt_bch.fderiv ((u i).2,0)
  change fderiv ℝ bch (0,0) _ = _ + (0 : LieAlg G) at e
  simp [e]

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable (ρ : G →* A) (D : LieAlg G →ₗ⁅ℝ⁆ A)
  (e : ∀ y, ρ (exp y) = NormedSpace.exp (D y))

include D e

omit [IsMatrixLie G] in
private lemma silk_rep (y) : Silk (fun y => ρ (exp y)) y := by
  simp only [e]
  exact silk_of ((MatLie.contDiff_exp.comp D.toLinearMap.toContinuousLinearMap.contDiff).of_le le_top)

omit [IsMatrixLie G] in
private lemma silk_facing (i x) : Silk (fun x => ρ (facing i x)) x :=
  (silk_rep ρ D e _).comp (silk_of (theta G i).contDiff)

omit [IsMatrixLie G] in
private lemma crank_facing {x : Stage G} {i} (k : Good (x i).2) (u) :
    crank (weather G) (fun x => ρ (facing i x)) x u = D (u i).2 * ρ (facing i x) := by
  let y := (x i).2
  let r (y : LieAlg G) := ρ (exp y)
  let L := D.toLinearMap.toContinuousLinearMap
  have h : HasFDerivAt r (fderiv ℝ r y) y := (silk_rep ρ D e y).has
  have p := DFunLike.congr_fun
    (h.comp x (theta G i).hasFDerivAt).fderiv (weather G x u)
  refine p.trans ?_
  change fderiv ℝ r y (fderiv ℝ bch (0,y) ((u i).2,0)) = D (u i).2 * r y
  have g := k.silk.has.comp (0:LieAlg G) (f:=fun v => (v,y))
    ((hasFDerivAt_id (0:LieAlg G)).prodMk (hasFDerivAt_const y (0:LieAlg G)))
  have h' : HasFDerivAt r (fderiv ℝ r y) (bch (0,y)) := by rw [show bch (0,y) = y from k.here]; exact h
  have z : HasFDerivAt r L 0 := by
    have b : HasFDerivAt NormedSpace.exp (1:A →L[ℝ] A) (L 0) := by
      rw [map_zero]; exact hasFDerivAt_exp_zero
    exact (b.comp 0 L.hasFDerivAt).congr_of_eventuallyEq (.of_forall e)
  exact DFunLike.congr_fun ((h'.comp 0 g).unique
    ((z.mul_const' (r y)).congr_of_eventuallyEq (by
      filter_upwards [k.act] with v a
      change ρ (exp (bch (v,y))) = _
      rw [a,map_mul]))) (u i).2

private lemma curvature (u v : Stage G) (i) :
    D (twist (weather G) 0 u v i).2 = D (-⁅(u i).2,(v i).2⁆) := by
  let B := weather G
  let f x := ρ (facing i x)
  have s : Silk f 0 := silk_facing ρ D e i _
  have h (u) : (fun x => crank B f x u) =ᶠ[𝓝 0] fun x => D (u i).2 * f x := by
    filter_upwards [conditions] with x k using crank_facing ρ D e (k i) u
  have a u : crank B f 0 u = D (u i).2 := by
    rw [(h u).eq_of_nhds]
    simp [f,facing]
  have b u v : crank B (crank B f) 0 u v = D (v i).2 * D (u i).2 := by
    rw [← crank_eval B (s.crank silk_weather),crank_congr B (h v),
      crank_mul B silk_const s,a,crank_const,zero_apply,zero_mul,zero_add]
  rw [← a, crank_apply,show B = weather G from rfl, weather_zero,
    twist, ← crank_swap silk_weather s,b,b,map_neg,D.map_lie]
  exact (neg_sub ..).symm

end

private lemma fans : Blows G (weather G) := by
  filter_upwards [conditions] with x k X i
  have s : Silk (cap X i) x := silk_facing X.ρ X.diff X.urep.ρ_exp _ _
  have t : Silk (flap X i) x := by
    unfold flap facing
    simp only [← exp_neg]
    exact (silk_rep X.ρ X.diff X.urep.ρ_exp _).comp (silk_of (theta G i).contDiff.neg)
  have f : ∀ u, crank (weather G) (cap X i) x u = X.diff (u i).2 * cap X i x :=
    crank_facing X.ρ X.diff X.urep.ρ_exp (k i)
  refine ⟨s,t,f,fun u => ?_⟩
  have h x : cap X i x * flap X i x = 1 := by
    rw [cap,flap,← map_mul,mul_inv_cancel,map_one]
  have b := crank_mul (weather G) t s u
  have e x : flap X i x * cap X i x = 1 := by
    rw [cap,flap,← map_mul,inv_mul_cancel,map_one]
  erw [funext e,crank_const,zero_apply,f,← mul_assoc (flap X i x)] at b
  have p := congrArg (· * flap X i x) (eq_neg_of_add_eq_zero_left b.symm)
  rwa [neg_mul,mul_assoc,mul_assoc (_*_ ) (cap X i x),h,mul_one,mul_one] at p

public theorem wind : Wind := by
  intro G _ _ _
  exact ⟨_,⟨silk_weather,weather_zero,fun x u i => rfl,fun x u i e => by
    simp [weather_apply,e]
    exact map_zero _,
    fun u v i =>
    let R := MatLie.realization G
    R.inj (curvature R.ρ R.d R.exp_eq u v i)⟩,fans⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
