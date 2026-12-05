module

public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.NormedInstances.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Banach

namespace OAI

/-!
Pointwise bilinear operations as bundled continuous bilinear maps.

* `HilbertSections.lift₂` from pointwise operators with membership proof; computes definitionally.
* `HilbertSections.map₂` on fields, with fallback zero if membership fails.
* `HilbertSections.map₂_apply` identifies the resulting section pointwise
  when the pointwise operator preserves membership.
-/

public noncomputable section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Sobolev.HilbertSections

variable {X A B E F G : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {r : (X → G) → Prop} [HasHilbertTopology r]

omit [CompleteSpace B] in
private theorem continuous_of_eval₂ (f : A →ₗ[ℝ] B →L[ℝ] HilbertSections r)
    (h : ∀ b x, Continuous (fun a => f a b x)) : Continuous f := by
  apply f.continuous_of_isClosed_graph
  have eq : (f.graph : Set (A × (B →L[ℝ] HilbertSections r))) =
      ⋂ b, ⋂ x, {a | f a.1 b x = a.2 b x} := by
    ext
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_graph_iff]
    constructor
    · intro ha b x
      rw [ha]
    · intro ha
      exact (ContinuousLinearMap.ext fun b => ext (ha b)).symm
  rw [eq]
  refine isClosed_iInter fun b => isClosed_iInter fun x =>
    isClosed_eq ((h b x).comp continuous_fst) ?_
  exact (eval x).continuous.comp ((ContinuousLinearMap.apply ℝ _ b).continuous.comp continuous_snd)

@[expose]
def lift₂ (ev : X → A →L[ℝ] B →L[ℝ] G) (h : ∀ a b, r (fun x => ev x a b)) :
    A →L[ℝ] B →L[ℝ] HilbertSections r :=
  let f : A →ₗ[ℝ] B →L[ℝ] HilbertSections r := {
    toFun a := lift (fun x => ev x a) (h a)
    map_add' _ _ := ContinuousLinearMap.ext fun _ => ext fun x => by
      change ev x (_ + _) _ = _
      rw [map_add]
      rfl
    map_smul' _ _ := ContinuousLinearMap.ext fun _ => ext fun x => by
      change ev x (_ • _) _ = _
      rw [map_smul]
      rfl }
  ⟨f, by
    apply continuous_of_eval₂
    intro b x
    exact ((ev x).flip b).continuous⟩

@[simp] theorem lift₂_apply (ev : X → A →L[ℝ] B →L[ℝ] G)
    (h : ∀ a b, r (fun x => ev x a b)) (a b x) : lift₂ ev h a b x = ev x a b := rfl

variable {p : (X → E) → Prop} [HasHilbertTopology p] {q : (X → F) → Prop} [HasHilbertTopology q]
  (D : X → E →L[ℝ] F →L[ℝ] G)

/-- Pointwise bilinear operation, lifted. Zero if the closure property fails. -/
def map₂ : HilbertSections p →L[ℝ] HilbertSections q →L[ℝ] HilbertSections r := by
  classical
  exact if h : ∀ (a : HilbertSections p) (b : HilbertSections q), r (fun x => D x (a x) (b x)) then
    lift₂ (fun x => (D x).bilinearComp (eval x) (eval x)) h
  else 0

theorem map₂_apply (h : ∀ (a : HilbertSections p) (b : HilbertSections q), r (fun x => D x (a x) (b x)))
    (a : HilbertSections p) (b : HilbertSections q) (x : X) :
    (map₂ D a b : HilbertSections r) x = D x (a x) (b x) := by
  delta map₂
  rw [dite_eq_left h]
  rfl

end Yamabe.Sobolev.HilbertSections

namespace Yamabe.Manifolds.Bundle

open Yamabe.Sobolev

variable {X E F : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : VectorBundle X E) (W : VectorBundle X F) (m : ℕ)

@[expose] def smulSobolev : (1 : VectorBundle X ℝ).SobolevSections m →L[ℝ] V.SobolevSections m →L[ℝ] V.SobolevSections m :=
  HilbertSections.map₂ (fun _ => ContinuousLinearMap.lsmul ℝ ℝ)

@[expose] def smulRightSobolev :
    (V.hom (1 : VectorBundle X ℝ)).SobolevSections m →L[ℝ] W.SobolevSections m →L[ℝ] (V.hom W).SobolevSections m :=
  HilbertSections.map₂ (fun _ => ContinuousLinearMap.smulRightL ℝ E F)

@[expose] def applySobolev : (V.hom W).SobolevSections m →L[ℝ] V.SobolevSections m →L[ℝ] W.SobolevSections m :=
  HilbertSections.map₂ (fun _ => ContinuousLinearMap.id ℝ (E →L[ℝ] F))

end Yamabe.Manifolds.Bundle

end

end OAI
