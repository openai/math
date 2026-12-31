module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelExistence
import all OAI.NumberTheory.Langlands.FundamentalCurve.Central

/-! Straighten with prescribed level. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory LieAlg LevelObject ArithmeticIntersections
local notation "Line" => Multiplicative ℝ

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

private theorem line_Ad (z : G) (x : LieAlg G) (t : Line) :
    line (Ad z x) t = z * line x t * z⁻¹ := by
  show exp (_ • _) = _
  rw [← map_smul, exp_Ad]; rfl

private theorem Ad_vel (s : Line →ₜ* G) (z : G) (hs : ∀ t, Commute (s t) z) :
    Ad z (vel s) = vel s := by
  apply line_injective
  apply DFunLike.ext
  intro t
  rw [line_Ad, line_vel, ← (hs t).eq]
  simp

end

variable {R : Arith} {P : PrimePlaces R}


private theorem avg {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (v : G → X) (hv : Continuous v)
    (f : X →ₗ[ℝ] Y) (y : Y) (h : ∀ g, f (v g) = y)
    (r : G → X →ₗ[ℝ] X) (hr : ∀ g u, r g (v u) = v (g*u)) :
    ∃ x, f x = y ∧ ∀ g, r g x = x := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hi : Integrable v (haarProb _) := hv.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, v g ∂haarProb _, ?_, fun g => ?_⟩
  · calc
      _ = ∫ g, f (v g) ∂haarProb _ :=
        (f.toContinuousLinearMap.integral_comp_comm hi).symm
      _ = _ := by simp [h]
  · calc
      _ = ∫ u, r g (v u) ∂haarProb _ :=
        ((r g).toContinuousLinearMap.integral_comp_comm hi).symm
      _ = ∫ u, v (g * u) ∂haarProb _ := by simp only [hr]
      _ = _ := integral_mul_left_eq_self ..

private theorem lift_aux {E H K : Type}
    [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
    [IsMatrixLie E] [IsMatrixLie H]
    [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsCompactLie K]
    (f : E →ₜ* H) (hf : Function.Surjective f) (j : K →ₜ* E)
    (s : Line →ₜ* H) (hs : ∀ t z, Commute (s t) z) :
    ∃ g : Line →ₜ* E, f.comp g = s ∧ ∀ t z, Commute (g t) (j z) := by
  obtain ⟨x,hx⟩ := LieAlg.map_surjective f hf (vel s)
  let v (g : K) := Ad (j g) x
  have hv : Continuous v := continuous_Ad.comp
    (j.continuous.prodMk continuous_const)
  have hm (g : K) : LieAlg.map f (v g) = vel s := by
    unfold v; rw [map_Ad, hx, Ad_vel s _ (fun _ => hs ..)]
  have hr (g u : K) : Ad (j g) (v u) = v (g * u) := by
    unfold v; rw [← Ad_mul, map_mul]
  obtain ⟨y,hy,hz⟩ := avg v hv (LieAlg.map f).toLinearMap (vel s) hm
    (fun g => (Ad (j g)).toLinearMap) hr
  change LieAlg.map f y = _ at hy
  refine ⟨line y, by rw [line_natural, hy, line_vel], ?_⟩
  intro t g
  let z := j g
  have hz : Ad z y = y := hz g
  have e := line_Ad z y t
  rw [hz] at e
  exact eq_mul_inv_iff_mul_eq.mp e

private theorem lift_central {i j : LevelObject P} (h : i ≤ j)
    (s : Line →ₜ* i.Z) (hs : ∀ t z, Commute (s t) z) :
    ∃ g : Line →ₜ* j.Z, (arrow h).comp g = s ∧ ∀ t z, Commute (g t) z := by
  obtain ⟨g,a,b⟩ := lift_aux (arrow h) (arrow_surjective h) (.inr Line j.G) s hs
  refine ⟨g, a, fun t z => Prod.ext (mul_comm _ _) ?_⟩
  have e := congrArg Prod.snd (b t z.2).eq
  exact e

public theorem prescribed_section [IsDirectedOrder (LevelObject P)]
    (i : LevelObject P) (s : Line →ₜ* i.Z)
    (hs : ∀ t z, Commute (s t) z) (ht : ∀ t, (s t).1 = t) :
    ∃ a : CentralSection P, a.app i = s := by
  classical
  have : Nonempty (LevelObject P) := ⟨i⟩
  have h (j : LevelObject P) : ∃ g, ∀ e : i ≤ j,
      (arrow e).comp g = s ∧ ∀ t z, Commute (g t) z := by
    by_cases e : i ≤ j
    · exact (lift_central e s hs).imp fun g h _ => h
    · exact ⟨.inl _ _, fun k => (e k).elim⟩
  choose g hg using h
  let u (j k : LevelObject P) : Line →ₜ* j.Z :=
    if e : j ≤ k then (arrow e).comp (g k) else .inl _ _
  let v (j) := lim atTop (u j)
  have cmp {j k} (e : j ≤ k) : (arrow e).comp (v k) = v j := by
    apply map_lim
    filter_upwards [eventually_ge_atTop k] with l hl
    simp only [u, dite_eq_left hl, dite_eq_left (e.trans hl), arrow_trans e hl]
    rfl
  have vi : v i = s := by
    let id : i.Z →ₜ* i.Z := .id _
    change id.comp (v i) = s
    refine (map_lim _ _ _ (fun _ => s) ?_).trans (lim_const ..)
    filter_upwards [eventually_ge_atTop i] with k e
    simp only [u, dite_eq_left e]
    exact (hg k e).1
  refine ⟨⟨v, ?_, ?_, fun e t => DFunLike.congr_fun (cmp e) t⟩, vi⟩
  · intro j t
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    have tm {n} (e : n ≤ k) : (v n t).1 = (v k t).1 := by
      rw [← cmp e]; exact (time_arrow e).fst _
    rw [tm hjk, ← tm hik, vi, ht]
  · intro j
    apply central_lim
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with k hik hjk
    simp only [u, dite_eq_left hjk]
    intro t z
    obtain ⟨z,rfl⟩ := arrow_surjective hjk z
    exact ((hg k hik).2 t z).map (arrow hjk)

public theorem tower_straight_at [ArtinLevelAPI] [LevelDirectedAPI] [SkewQuotientAPI]
    {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    (h : m.IsLevel) :
    ∃ T : Tower B, T.Valid ∧ T.Straight m := by
  have := LevelDirectedAPI.directed B
  let i := LevelObject.of m h
  obtain ⟨s,e⟩ := prescribed_section i (.inl Line G)
    (fun t z => Prod.ext (mul_comm ..)
      (show (1 : G)*_ = _*1 from (one_mul _).trans (mul_one _).symm)) (fun _ => rfl)
  obtain ⟨T,hT,hs⟩ := tower_for_section s
  refine ⟨T,hT,(T.proj_proj h).straight_iff.mpr ?_⟩
  apply DFunLike.ext
  rintro ⟨t,k⟩
  have u := hs i t
  rw [e] at u
  change T.proj m (t,1) = (t,1) at u
  change T.proj m (t,k) = (t,_)
  conv_lhs => rw [show (t,k) = (t,1) * (1,k) by simp, map_mul, u,
    (T.proj_proj h).timePreserving.compact]
  exact Prod.ext (mul_one _) (one_mul _)

end OAI.NumberTheory.Langlands.FundamentalCurve
