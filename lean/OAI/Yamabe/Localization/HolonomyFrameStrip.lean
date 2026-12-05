module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyFrame
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.Operator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.Localization.HolonomyStrip
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Manifolds.Riemannian.Regularity

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Strip estimate for frame tests -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

private def M : ℝ :=
  max 1 (max ‖DualityComponents.ofPlus (E := GaugeAlgebra)‖ ‖DualityComponents.ofMinus (E := GaugeAlgebra)‖)

private lemma M_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma sd_est (ω : Alternating E4 GaugeAlgebra 2) :
    ‖ω‖ ≤ M * (‖DualityComponents.plus ω‖ + ‖DualityComponents.minus ω‖) := by
  conv_lhs => rw [← DualityComponents.ofPlus_add_ofMinus ω]
  rw [mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (DualityComponents.ofPlus.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _))
  · exact (DualityComponents.ofMinus.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (norm_nonneg _))

section

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma sd_via {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible)
    (ω : Alternating E GaugeAlgebra 2) (v : Fin 2 → E) :
    ‖ω v‖ ≤ M * (‖DualityComponents.plusVia θ ω‖ + ‖DualityComponents.minusVia θ ω‖) * ∏ i, ‖θ (v i)‖ := by
  have h := (Alternating.pull θ.inverse ω).le_opNorm (fun i => θ (v i))
  change ‖ω (fun i => θ.inverse (θ (v i)))‖ ≤ _ at h
  simp only [hθ.inverse_apply_self] at h
  exact h.trans (mul_le_mul_of_nonneg_right (sd_est _) (by positivity))

variable [RegularModel X ⊤] [FiniteDimensional ℝ E] [RegularModel Y ⊤] [FiniteDimensional ℝ F]
  {B : Bundle X SpinGaugeGroup} {z : Configuration X} {T : FrameTest X Y} {y : Y}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma curv_frame (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z)
    (ht : T.Regular B) (hy : y ∈ T.dom) (v : Fin 2 → F) :
    ‖(1 : Bundle Y AdjointGaugeGroup).curvatureWithin (T.configuration B z).A T.dom y v‖ =
      ‖B.adjointGaugeBundle.curvature z.A (T.f y) (fun i => diffWithin T.f T.dom y (v i))‖ := by
  rw [← Bundle.adjointGaugeBundle_one]
  have ha : B.adjointGaugeBundle.SmoothConnectionWithin 1 z.A univ (T.f y) := (hz _).A.of_le le_top
  have hb : B.adjointGaugeBundle.RegularWithin 2 univ (T.f y) := ((hB.push SpinGaugeGroup.adj).of_le le_top) _
  have hd := ht.so _ hy
  have ha' := ha.pullWithin hy ht.ud uniqueDiffOnLeaves_univ (hd.of_le le_top) (mapsTo_univ ..)
    (((hB.push SpinGaugeGroup.adj).of_le le_top) _)
  change ‖(1 : Bundle Y SpinGaugeGroup).adjointGaugeBundle.curvatureWithin
    ((B.adjointGaugeBundle.pull T.f).gaugeWithin (1 : Bundle Y SpinGaugeGroup).adjointGaugeBundle (SpinGaugeGroup.adj ∘ T.k)
      (Connection.pullWithin T.f T.dom z.A) T.dom) T.dom y v‖ = _
  rw [Bundle.curvatureWithin_gaugeWithin (Q := (1 : Bundle Y SpinGaugeGroup).adjointGaugeBundle) (u := SpinGaugeGroup.adj ∘ T.k)
      hy ht.ud (hb.pull (hd.of_le le_top) (mapsTo_univ ..))
      (Bundle.regularWithin_one.push SpinGaugeGroup.adj) ha' (((ht.ho _ hy).push SpinGaugeGroup.adj).of_le le_top),
    Bundle.curvatureWithin_pullWithin hy ht.ud uniqueDiffOnLeaves_univ (hd.of_le le_top) (mapsTo_univ ..) hb ha]
  exact AdjointGaugeGroup.norm_ad _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma curv_bound (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z)
    (ht : T.Regular B) (hy : y ∈ T.dom) {q : Equation X} (hq : Equation.RegularBackground B.rotationBundle q)
    (v w : F) :
    ‖(1 : Bundle Y AdjointGaugeGroup).curvatureWithin (T.configuration B z).A T.dom y ![w,v]‖ ≤
      M * ((‖q.Fplus B z.A (T.f y)‖ + ‖q.Fminus B z.A (T.f y)‖) *
        ‖T.θ q.solderForm y v‖ * ‖T.θ q.solderForm y w‖) := by
  rw [curv_frame hB hz ht hy]
  refine (sd_via (hq.solder _ (mem_univ (T.f y))).isInvertible _ _).trans (le_of_eq ?_)
  have he (u) : ‖T.θ q.solderForm y u‖ = ‖q.solderForm (T.f y) (diffWithin T.f T.dom y u)‖ :=
    (SO4.val _).norm_map _
  rw [he, he, Fin.prod_univ_two]
  conv_lhs => rhs; rw [mul_comm]
  simp only [mul_assoc]
  rfl

end

/-- Frame version of the holonomy strip estimate.
Bound in terms of speeds in the pulled solder, and ambient curvatures. -/
theorem FrameTest.strip :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
      {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤] [FiniteDimensional ℝ F]
      {B : Bundle X SpinGaugeGroup} {z : Configuration X} {q : Equation X}
      (_ : B.Regular ⊤) (_ : B.SmoothConfig ⊤ z) (_ : Equation.RegularBackground B.rotationBundle q)
      {T : FrameTest X Y} (_ : T.Regular B)
      {a b : ℝ} (_ : a ≤ b)
      {γ : ℝ × ℝ → Y} (_ : SmoothOn ⊤ γ (Icc a b ×ˢ Icc (0:ℝ) 1))
      (_ : MapsTo γ (Icc a b ×ˢ Icc (0:ℝ) 1) T.dom)
      (_ : ∀ r ∈ Icc a b, γ (r,1) = γ (r,0))
      {c : GaugeGroup} (_ : ∀ g, Commute c g)
      {w : ℝ × ℝ → ℝ} (_ : ContinuousOn w (Icc a b ×ˢ Icc (0:ℝ) 1))
      (_ : ∀ u ∈ Icc a b ×ˢ Icc (0:ℝ) 1,
        let y := γ u
        let x := T.f y
        let d := diffWithin γ (Icc a b ×ˢ Icc (0:ℝ) 1) u
        (‖q.Fplus B z.A x‖ + ‖q.Fminus B z.A x‖) *
          ‖T.θ q.solderForm y (d (1,0))‖ * ‖T.θ q.solderForm y (d (0,1))‖ ≤ w u),
      |dist (T.holonomy B z (fun t => γ (b,t))) c - dist (T.holonomy B z (fun t => γ (a,t))) c| ≤
        C * (∫ r in a..b, ∫ t in (0:ℝ)..1, w (r,t)) := by
  obtain ⟨C,hC,h⟩ := Holonomy.strip
  refine ⟨C * M, mul_pos hC M_pos, ?_⟩
  intro X E _ _ _ _ _ _ _ Y F _ _ _ _ _ _ _ B z q hB hz hq T ht a b hab γ hγ hm he c hc w hw ge
  refine (h ht.ud (co_of_xo (ht.configuration hB hz)) hab hγ hm he hc
    (hw.const_mul M) (fun u hu => (curv_bound hB hz ht (hm hu) hq ..).trans
      (mul_le_mul_of_nonneg_left (ge _ hu) M_pos.le))).trans (le_of_eq ?_)
  simp only [intervalIntegral.integral_const_mul, mul_assoc]

end Yamabe.Localization.Holonomy

end
end
end OAI
