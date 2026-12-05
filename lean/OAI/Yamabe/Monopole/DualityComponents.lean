module

public import OAI.Yamabe.Monopole.DualityComponentsDefs
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Alternating.Pullback
import OAI.Yamabe.Manifolds.BundleLinearEquiv
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Monopole.DualityRepresentations
import OAI.Yamabe.Monopole.SpinForms

namespace OAI

/-!
# Components via a coframe

Pointwise covariance under pullback, norm bounds, and smooth dependence on
a coframe. These are immediate from the component operations on two-forms:
pullback; projection onto self-dual and anti-self-dual components, and the
inclusions of these.

Rotation/gauge covariance and the resulting smoothness in bundles handled
separately.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

namespace DualityComponents

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
private theorem pull_inverse_aux {A : E →L[ℝ] F} (hA : A.IsInvertible)
    (c : F →L[ℝ] E4) (ω : Alternating F V 2) :
    Alternating.pull (c ∘L A).inverse (Alternating.pull A ω) = Alternating.pull c.inverse ω := by
  rw [hA.inverse_comp_of_right, Alternating.pull_comp, ← Alternating.pull_comp A,
    hA.self_comp_inverse, Alternating.pull_id]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem plusVia_pull {c : F →L[ℝ] E4}
    {A : E →L[ℝ] F} (hA : A.IsInvertible) (ω : Alternating F V 2) :
    plusVia (c ∘L A) (Alternating.pull A ω) = plusVia c ω := by
  rw [plusVia_apply, plusVia_apply, pull_inverse_aux hA]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem minusVia_pull {c : F →L[ℝ] E4}
    {A : E →L[ℝ] F} (hA : A.IsInvertible) (ω : Alternating F V 2) :
    minusVia (c ∘L A) (Alternating.pull A ω) = minusVia c ω := by
  rw [minusVia_apply, minusVia_apply, pull_inverse_aux hA]

-- Auxiliary estimates in a fixed frame. The constants depend only on V.

omit [FiniteDimensional ℝ V] in
private theorem plus_minus_bound_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : Alternating E4 V 2,
      ‖plus ω‖ + ‖minus ω‖ ≤ C * ‖ω‖ := by
  let C := ‖plus (E := V)‖ + ‖minus (E := V)‖
  refine ⟨C + 1, add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) one_pos, ?_⟩
  intro ω
  calc
    _ ≤ ‖plus (E := V)‖ * ‖ω‖ + ‖minus (E := V)‖ * ‖ω‖ :=
      add_le_add (plus.le_opNorm _) (minus.le_opNorm _)
    _ = C * ‖ω‖ := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

omit [FiniteDimensional ℝ V] in
private theorem bound_plus_minus_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : Alternating E4 V 2,
      ‖ω‖ ≤ C * (‖plus ω‖ + ‖minus ω‖) := by
  let C := max 1 (max ‖ofPlus (E := V)‖ ‖ofMinus (E := V)‖)
  refine ⟨C, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro ω
  calc
    _ = ‖ofPlus (plus ω) + ofMinus (minus ω)‖ := by rw [ofPlus_add_ofMinus]
    _ ≤ ‖ofPlus (plus ω)‖ + ‖ofMinus (minus ω)‖ := norm_add_le _ _
    _ ≤ C * ‖plus ω‖ + C * ‖minus ω‖ := add_le_add
      ((ofPlus.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
      ((ofMinus.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
    _ = _ := (mul_add _ _ _).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem exists_norm_via_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E →L[ℝ] E4) (ω : Alternating E V 2),
      ‖plusVia c ω‖ + ‖minusVia c ω‖ ≤ ‖c.inverse‖ ^ 2 * C * ‖ω‖ := by
  obtain ⟨C,hC,h⟩ := plus_minus_bound_aux (V := V)
  refine ⟨C,hC, fun c ω => ?_⟩
  rw [plusVia_apply, minusVia_apply]
  refine (h _).trans ((mul_le_mul_of_nonneg_left (Alternating.norm_pull_le _ _) hC.le).trans_eq ?_)
  ac_rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem exists_norm_le_via :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E →L[ℝ] E4), c.IsInvertible →
      ∀ ω : Alternating E V 2, ‖ω‖ ≤ ‖c‖ ^ 2 * C * (‖plusVia c ω‖ + ‖minusVia c ω‖) := by
  obtain ⟨C,hC,h⟩ := bound_plus_minus_aux (V := V)
  refine ⟨C,hC, fun c hc ω => ?_⟩
  rw [plusVia_apply, minusVia_apply]
  calc
    ‖ω‖ = ‖Alternating.pull c (Alternating.pull c.inverse ω)‖ := by
      rw [← Alternating.pull_comp, hc.inverse_comp_self, Alternating.pull_id]
    _ ≤ ‖Alternating.pull c.inverse ω‖ * ‖c‖ ^ 2 := Alternating.norm_pull_le _ _
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (‖c‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)

variable {X : Type} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {c : X → E →L[ℝ] E4} {s : Set X} {x : X}

omit [FiniteDimensional ℝ V] in
private theorem sw_pull_aux (hc : SmoothWithin n c s x) (hc' : (c x).IsInvertible) :
    SmoothWithin n (fun y => (Alternating.pullL (c y).inverse : Alternating E V 2 →L[ℝ] Alternating E4 V 2)) s x :=
  (Smooth.of_contDiff Alternating.contDiff_pullL).comp_smoothWithin (hc.clm_inverse hc')

omit [FiniteDimensional ℝ V] in
theorem sw_plusVia_aux (hc : SmoothWithin n c s x) (hc' : (c x).IsInvertible) :
    SmoothWithin n (fun y => plusVia (V := V) (c y)) s x := by
  unfold plusVia
  exact smoothWithin_const.clm_comp (sw_pull_aux hc hc')

omit [FiniteDimensional ℝ V] in
theorem sw_minusVia_aux (hc : SmoothWithin n c s x) (hc' : (c x).IsInvertible) :
    SmoothWithin n (fun y => minusVia (V := V) (c y)) s x := by
  unfold minusVia
  exact smoothWithin_const.clm_comp (sw_pull_aux hc hc')

end DualityComponents

end Yamabe.Monopole

end
end OAI

namespace OAI

/-!
# Components via a coframe: gauge covariance and bundle constructions

Gauge covariance when simultaneously changing coefficients of the tensor
and rotating the coframe is precisely the SO(4)-equivariance statement
for component projection. Combining with pullback covariance gives
bundle regularity by trivializing. The bundle lemma requires no regularity
or normalization of frames themselves.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

namespace DualityComponents

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem plusVia_gauge {c : E →L[ℝ] E4}
    (g : SO4) (h : V ≃L[ℝ] V) (ω : Alternating E V 2) :
    plusVia ((SO4.gl g).toContinuousLinearMap ∘L c)
      (Alternating.map h.toContinuousLinearMap ω) = rotMap (g, h) (plusVia c ω) := by
  rw [plusVia_apply, plusVia_apply, ContinuousLinearMap.inverse_equiv_comp,
    Alternating.pull_map, Alternating.pull_comp]
  exact plus_rotMap (g,h) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem minusVia_gauge {c : E →L[ℝ] E4}
    (g : SO4) (h : V ≃L[ℝ] V) (ω : Alternating E V 2) :
    minusVia ((SO4.gl g).toContinuousLinearMap ∘L c)
      (Alternating.map h.toContinuousLinearMap ω) = rotMapAnti (g, h) (minusVia c ω) := by
  rw [minusVia_apply, minusVia_apply, ContinuousLinearMap.inverse_equiv_comp,
    Alternating.pull_map, Alternating.pull_comp]
  exact minus_rotMap (g,h) _

section

variable {X : Type} [TopologicalSpace X] [Space X]
  {U : VectorBundle X E} {P : Bundle X SO4} {Q : VectorBundle X V}
  {n : ℕ∞} {c : X → E →L[ℝ] E4} {s : Set X} {x : X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem vw_via_aux
    (hc : (U.hom (P.push SO4.gl)).SmoothSectionWithin n c s x)
    (hc' : (c x).IsInvertible)
    (via : (E →L[ℝ] E4) → (Alternating E V 2) →L[ℝ] DualityComponents V)
    (act : SO4 × (V ≃L[ℝ] V) → DualityComponents V ≃L[ℝ] DualityComponents V)
    (sm : ∀ {a : X → E →L[ℝ] E4}, SmoothWithin n a s x → (a x).IsInvertible →
      SmoothWithin n (fun y => via (a y)) s x)
    (pull : ∀ {a : E →L[ℝ] E4} {A : E →L[ℝ] E}, A.IsInvertible →
      ∀ ω, via (a ∘L A) (Alternating.pull A ω) = via a ω)
    (gauge : ∀ {a : E →L[ℝ] E4} (g : SO4) (h : V ≃L[ℝ] V) ω,
      via ((SO4.gl g).toContinuousLinearMap ∘L a)
        (Alternating.map h.toContinuousLinearMap ω) = act (g,h) (via a ω)) :
    ((U.alternatingTensors Q 2).hom ((P.prod Q).push act)).SmoothSectionWithin n
      (fun y => via (c y)) s x := by
  -- Write the coframe in the bundles' center frames.
  let c' := fun y => ((U.frame x y).arrowCongr (SO4.gl (P.frame x y))).symm (c y)
  have hi : (c' x).IsInvertible := by
    change ((SO4.gl (P.frame x x)).symm.toContinuousLinearMap ∘L
      ((c x) ∘L (U.frame x x).toContinuousLinearMap)).IsInvertible
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (hc'.comp ContinuousLinearMap.isInvertible_equiv)
  have hv := sm (a := c') hc hi
  unfold Bundle.SmoothSectionWithin
  refine Eq.mp (congrArg (fun f => SmoothWithin n f s x) ?_) hv
  funext y
  let u := U.frame x y
  let g := P.frame x y
  let h := Q.frame x y
  -- Combined equivariance in the three bundle frames.
  apply ContinuousLinearMap.ext
  intro ω
  change via (c' y) ω = (act (g,h)).symm (via (c y) (Alternating.frame u h ω))
  apply (act (g,h)).injective
  have he : (SO4.gl g).toContinuousLinearMap ∘L
      ((c' y) ∘L u.symm.toContinuousLinearMap) = c y :=
    (u.arrowCongr (SO4.gl g)).apply_symm_apply _
  rw [ContinuousLinearEquiv.apply_symm_apply, ← he, Alternating.frame_def, gauge,
    pull ContinuousLinearMap.isInvertible_equiv]

omit [FiniteDimensional ℝ V] in
theorem vw_plusVia
    (hc : (U.hom (P.push SO4.gl)).SmoothSectionWithin n c s x)
    (hc' : (c x).IsInvertible) :
    ((U.alternatingTensors Q 2).hom ((P.prod Q).push rotMap)).SmoothSectionWithin n
      (fun y => plusVia (c y)) s x :=
  vw_via_aux hc hc' plusVia rotMap sw_plusVia_aux plusVia_pull plusVia_gauge

omit [FiniteDimensional ℝ V] in
theorem vw_minusVia
    (hc : (U.hom (P.push SO4.gl)).SmoothSectionWithin n c s x)
    (hc' : (c x).IsInvertible) :
    ((U.alternatingTensors Q 2).hom ((P.prod Q).push rotMapAnti)).SmoothSectionWithin n
      (fun y => minusVia (c y)) s x :=
  vw_via_aux hc hc' minusVia rotMapAnti sw_minusVia_aux minusVia_pull minusVia_gauge

end

end DualityComponents

end Yamabe.Monopole

end
end OAI
