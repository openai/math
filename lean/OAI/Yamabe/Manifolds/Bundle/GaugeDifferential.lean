module
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.NormedInstances.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.Yamabe.Manifolds.InfinitesimalAction
import OAI.Yamabe.Monopole.ConfigurationPullbackLinear
import OAI.Yamabe.Manifolds.Bundle.LocalAgreement
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Lie.Tangent
import OAI.Yamabe.Monopole.ChiralActionLie

namespace OAI

/-!
# Infinitesimal gauge action

Linearity in the generator, naturality, regularity, and interpretation as
the derivative along a one-parameter group of gauge transformations.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [RegularModel X ⊤] [RegularModel Y ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

namespace Manifolds.Bundle

variable {B C : Bundle X SpinGaugeGroup} {ξ η : X → Monopole.GaugeAlgebra} {z w : Configuration X}

omit [RegularModel X ⊤] in
theorem actionDerivativeWithin_A :
    (B.actionDerivativeWithin ξ z s).A = -B.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup z.A) ξ s := rfl

omit [RegularModel X ⊤] in
theorem actionDerivativeWithin_v :
    (B.actionDerivativeWithin ξ z s).v = fun x => Spinor.act (ξ x) (z.v x) := rfl

theorem AgreesWithin.actionDerivativeWithin_congr (hB : B.AgreesWithin C s x)
    (hξ : ξ =ᶠ[𝓝[insert x s] x] η) (hz : z x = w x) :
    B.actionDerivativeWithin ξ z s x = C.actionDerivativeWithin η w s x := by
  apply Prod.ext
  · exact congrArg Neg.neg <| (hB.push SpinGaugeGroup.adGauge).covariantDerivativeWithin_congr
      (congrArg (fun a : ConfigurationFiber X => Lie.ad AdjointGaugeGroup ∘L a.1) hz) hξ
  · change Spinor.act (ξ x) (z x).2 = _
    rw [hz, hξ.self_of_nhdsWithin (mem_insert _ _)]
    rfl

theorem actionDerivativeWithin_congr (hx : x ∈ s) (hξ : ξ =ᶠ[𝓝[s] x] η) (hz : z x = w x) :
    B.actionDerivativeWithin ξ z s x = B.actionDerivativeWithin η w s x :=
  AgreesWithin.actionDerivativeWithin_congr .rfl (by rwa [insert_eq_of_mem hx]) hz

theorem actionDerivativeWithin_mono {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 1 ξ s x) :
    B.actionDerivativeWithin ξ z r x = B.actionDerivativeWithin ξ z s x :=
  Prod.ext (congrArg Neg.neg (covariantDerivativeWithin_mono_of_mem_nhdsWithin hξ hx hr hs hrs)) rfl

theorem actionDerivativeWithin_of_mem (hs : s ∈ 𝓝 x) :
    B.actionDerivativeWithin ξ z s x = B.actionDerivative ξ z x :=
  Prod.ext (congrArg Neg.neg (covariantDerivativeWithin_of_mem_nhds hs)) rfl

omit [RegularModel X ⊤] in
theorem actionDerivativeWithin_A_one (ξ : X → Monopole.GaugeAlgebra) (z : Configuration X)
    (s : Set X) (x : X) (v : E) :
    ((1 : Bundle X SpinGaugeGroup).actionDerivativeWithin ξ z s).A x v =
      -diffWithin ξ s x v + Lie.ad AdjointGaugeGroup (ξ x) (z.A x v) := by
  rw [actionDerivativeWithin_A, gaugeAlgebraBundle, push_one, Pi.neg_apply, one_covariantDerivativeWithin]
  change -(_ + Lie.ad AdjointGaugeGroup (z.A x v) (ξ x)) = _
  rw [neg_add, Lie.ad_skew, neg_neg]
  rfl

omit [RegularModel X ⊤] in
theorem actionDerivativeWithin_zero : B.actionDerivativeWithin 0 z s = 0 := by
  apply Configuration.ext
  · rw [actionDerivativeWithin_A, covariantDerivativeWithin_zero, neg_zero]
    rfl
  · rw [actionDerivativeWithin_v]; funext x; rw [Pi.zero_apply, map_zero]; rfl

theorem actionDerivativeWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 1 ξ s x)
    (hη : B.gaugeAlgebraBundle.SmoothSectionWithin 1 η s x) :
    B.actionDerivativeWithin (ξ+η) z s x = B.actionDerivativeWithin ξ z s x + B.actionDerivativeWithin η z s x := by
  apply Prod.ext
  · change -B.gaugeAlgebraBundle.covariantDerivativeWithin _ (ξ+η) s x = _
    rw [covariantDerivativeWithin_add hx hs hξ hη, neg_add]; rfl
  · change Spinor.act ((ξ+η) x) _ = _
    rw [Pi.add_apply, map_add]; rfl

omit [RegularModel X ⊤] in
theorem actionDerivativeWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (a : ℝ) :
    B.actionDerivativeWithin (a • ξ) z s x = a • B.actionDerivativeWithin ξ z s x := by
  apply Prod.ext
  · change -B.gaugeAlgebraBundle.covariantDerivativeWithin _ (a • ξ) s x = _
    rw [covariantDerivativeWithin_const_smul hx hs a, ← smul_neg]; rfl
  · change Spinor.act (a • ξ x) _ = _
    rw [map_smul]; rfl

theorem actionDerivative_add (hξ : B.gaugeAlgebraBundle.SmoothSection 1 ξ)
    (hη : B.gaugeAlgebraBundle.SmoothSection 1 η) :
    B.actionDerivative (ξ+η) z = B.actionDerivative ξ z + B.actionDerivative η z :=
  funext fun x => actionDerivativeWithin_add (mem_univ _) uniqueDiffOnLeaves_univ (hξ x) (hη x)

theorem actionDerivative_smul (a : ℝ) :
    B.actionDerivative (a • ξ) z = a • B.actionDerivative ξ z :=
  funext fun _ => actionDerivativeWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ _

theorem actionDerivativeWithin_pullWithin {B : Bundle Y SpinGaugeGroup}
    {ξ : Y → Monopole.GaugeAlgebra} {z : Configuration Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t)
    (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 1 ξ t (f x)) :
    (B.pull f).actionDerivativeWithin (ξ ∘ f) (z.pullW f s) s x = (B.actionDerivativeWithin ξ z t).pullW f s x :=
  Prod.ext (congrArg Neg.neg
    (covariantDerivativeWithin_pullWithin (A := Connection.ad AdjointGaugeGroup z.A) hx hs ht hf hm hξ)) rfl

theorem actionDerivativeWithin_actWithin {k : X → SpinGaugeGroup}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 1 s x) (hC : C.RegularWithin 1 s x)
    (hk : B.SmoothBundleMapWithin C 1 k s x) (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 1 ξ s x) :
    C.actionDerivativeWithin (fun y => SpinGaugeGroup.adGauge (k y) (ξ y)) (B.actWithin C k z s) s x =
      (B.actionDerivativeWithin ξ z s).linAct k x := by
  refine Prod.ext ?_ (SpinGaugeGroup.act_pos _ _ _)
  change -C.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup _) _ s x =
    (SpinGaugeGroup.adGauge (k x)).toContinuousLinearMap ∘L (-B.gaugeAlgebraBundle.covariantDerivativeWithin _ ξ s x)
  rw [ContinuousLinearMap.comp_neg]
  apply congrArg Neg.neg
  refine (covariantDerivativeWithin_congr hx ?_ EventuallyEq.rfl).trans
    (covariantDerivativeWithin_gaugeWithin hx hs (hB.push SpinGaugeGroup.adGauge).self (hC.push SpinGaugeGroup.adGauge).self
      (hk.push SpinGaugeGroup.adGauge) hξ)
  exact (gaugeWithin_push (Lie.Ad AdjointGaugeGroup) hx hs (hk.push SpinGaugeGroup.adj) z.A).symm

variable {n : ℕ∞}

theorem SmoothConfigWithin.actionDerivativeWithin (hz : B.SmoothConfigWithin n z s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin (n+1) s x) (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin (n+1) ξ s x) :
    B.configDifferences.SmoothSectionWithin n (B.actionDerivativeWithin ξ z s) s x := by
  have hA := hz.A.ad hx hs ((hB.push SpinGaugeGroup.adj).of_le le_add_self)
  have ha : (B.gaugeAlgebraBundle.hom (B.positiveSpinors.hom B.positiveSpinors)).SmoothSectionWithin n (fun _ => Spinor.act) s x :=
    smoothSectionWithin_intertwiner₂ (fun y => SpinGaugeGroup.act_pos (B.frame x y))
  exact (hA.covariantDerivativeWithin hx hs (hB.push SpinGaugeGroup.adGauge) hξ).neg.prodMk ((ha.clm_apply (hξ.of_le le_self_add)).clm_apply hz.v)

theorem SmoothConfig.actionDerivative (hz : B.SmoothConfig n z) (hB : B.Regular (n+1))
    (hξ : B.gaugeAlgebraBundle.SmoothSection (n+1) ξ) :
    B.configDifferences.SmoothSection n (B.actionDerivative ξ z) :=
  fun x => SmoothConfigWithin.actionDerivativeWithin (hz x) (mem_univ _) uniqueDiffOnLeaves_univ (hB x) (hξ x)

section Exponential

open scoped LieCharts
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {v : X → Lie G}

private theorem deriv_logDerivativeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hv : SmoothWithin 1 v s x) :
    HasDerivAt (fun t : ℝ => Lie.logDerivativeWithin (fun y => Lie.exp G (t • v y)) s x)
      (diffWithin v s x) 0 := by
  have hm := (Lie.smooth_exp G).of_le (show 2 ≤ _ from le_top)
  have rw1 (t : ℝ) :
      Lie.logDerivativeWithin (fun y => Lie.exp G (t • v y)) s x =
        Lie.logDerivative (Lie.exp G) (t • v x) ∘L (t • diffWithin v s x) := by
    -- Ordinary derivative commutes with constant scalar multiplication:
    -- special case of the covariant derivative for trivial bundle + zero connection.
    have hv' : diffWithin (t • v) s x = t • diffWithin v s x := by
      rw [← one_covariantDerivativeWithin_zero_conn, covariantDerivativeWithin_const_smul hx hs, one_covariantDerivativeWithin_zero_conn]
    rw [← hv']
    exact diffWithin_comp hx hs ((hm.of_le (by decide)) _)
      (smoothWithin_const.smul hv) (mapsTo_univ _ _)
  have hd : Smooth 1 (Lie.logDerivative (Lie.exp G)) := (Lie.smooth_logDerivative_exp G).of_le le_top
  have h := smooth_iff.mp (hd.comp ((smooth_id (X := ℝ)).smul (smooth_const (y := v x))))
  have d := h.differentiable (by simp) (0 : ℝ)
  simpa [rw1, Function.comp_def, Lie.logDerivative_exp_zero] using
    d.hasDerivAt.clm_comp ((hasDerivAt_id' (0 : ℝ)).smul_const (diffWithin v s x))

/-- The negative covariant derivative is the differential of forward gauge action. -/
theorem hasDerivAt_gaugeWithin_exp {P : Bundle X G}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hv : P.ad.SmoothSectionWithin 1 v s x) (A : Connection X G) :
    HasDerivAt (fun t : ℝ => P.gaugeWithin P (fun y => Lie.exp G (t • v y)) A s x)
      (-P.ad.covariantDerivativeWithin (Connection.ad G A) v s x) 0 := by
  let w y := (P.ad.frame x y).symm (v y)
  have hw : SmoothWithin 1 w s x := hv
  -- In local coordinates the gauge transformation is exp(t * w).
  have hr (t : ℝ) : (P.frame x)⁻¹ * (fun y => Lie.exp G (t • v y))⁻¹ * P.frame x =
      fun y => Lie.exp G (t • (-w y)) := by
    funext y
    change _ = Lie.exp G (t • -(Lie.Ad G (P.frame x y)).symm (v y))
    rw [show (Lie.Ad G (P.frame x y)).symm = Lie.Ad G (P.frame x y)⁻¹ from
      (map_inv _ _).symm, smul_neg, ← map_smul, ← map_neg, Lie.exp_Ad, Lie.exp_neg, inv_inv]
    rfl
  have hcov : -P.ad.covariantDerivativeWithin (Connection.ad G A) v s x =
      Lie.ad G (v x) ∘L A x + diffWithin (fun y => -w y) s x := by
    have hw' : diffWithin (fun y => -w y) s x = -diffWithin w s x := by
      change diffWithin (-w) s x = _
      rw [← one_covariantDerivativeWithin_zero_conn, covariantDerivativeWithin_neg hx hs, one_covariantDerivativeWithin_zero_conn]
    rw [hw', covariantDerivativeWithin, neg_add_rev]
    congr 1
    ext z
    exact (Lie.ad_skew G _ _).symm
  rw [hcov]
  simp only [gaugeWithin, hr]
  refine HasDerivAt.add ?_ (deriv_logDerivativeWithin hx hs hw.neg)
  simpa [Lie.ad] using
    ((Lie.Ad G).hasDerivAt_expGL (v x)).clm_comp (hasDerivAt_const 0 (A x))

end Exponential

/-- Derivative of the gauge action at the identity along a vertical exponential. -/
theorem hasDerivAt_actWithin_exp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 1 ξ s x) (z : Configuration X) :
    HasDerivAt (fun t : ℝ => B.actWithin B (fun y => Lie.exp SpinGaugeGroup (0, t • ξ y)) z s x)
      (B.actionDerivativeWithin ξ z s x) 0 := by
  have hk (t : ℝ) :
      SpinGaugeGroup.adj ∘ (fun y => Lie.exp SpinGaugeGroup (0, t • ξ y)) =
        fun y => Lie.exp AdjointGaugeGroup (t • ξ y) := by
    funext y
    rw [Function.comp_apply, SpinGaugeGroup.adj.map_exp, SpinGaugeGroup.dLie_adj]
    rfl
  unfold actWithin
  simp only [hk]
  refine (hasDerivAt_gaugeWithin_exp (P := B.adjointGaugeBundle) hx hs hξ z.A).prodMk ?_
  have ht (t : ℝ) : t • ((0, ξ x) : Lie SpinGaugeGroup) = (0, t • ξ x) :=
    Prod.ext (smul_zero _) rfl
  simpa [ht, SpinGaugeGroup.dLie_pos_gauge] using SpinGaugeGroup.pos.hasDerivAt_expGL_apply (0, ξ x) (z.v x)

theorem hasDerivAt_act_exp (hξ : B.gaugeAlgebraBundle.SmoothSectionAt 1 ξ x) (z : Configuration X) :
    HasDerivAt (fun t : ℝ => B.act B (fun y => Lie.exp SpinGaugeGroup (0, t • ξ y)) z x)
      (B.actionDerivative ξ z x) 0 :=
  hasDerivAt_actWithin_exp (mem_univ _) uniqueDiffOnLeaves_univ hξ z

end Manifolds.Bundle
end Yamabe

end

end OAI
