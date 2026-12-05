module
public import OAI.Yamabe.Continuation.CubeEquivalence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

namespace OAI

/-!
# Cube lift

Maps pinned on the boundary lift through covers, continuously in the
compact-open topology.
-/

public section
noncomputable section
namespace Yamabe.Continuation.RationalCohomology.RelativeMap

open Topology Set unitInterval

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

variable [PreconnectedSpace X]
variable {G E : Type*} [TopologicalSpace G] [Group G] [TopologicalSpace E]

private theorem lift_side {p : E → G} (hp : IsCoveringMap p)
    (e : E) (he : p e = 1) {S : Set X} (hS : S.Nonempty) :
    ∃ u : C(RelativeMap (side S) G × X × I, E),
      (∀ f z, p (u (f, z)) = f z) ∧
      ∀ f, ∀ z ∈ side S, u (f, z) = e := by
  let H : C(I × RelativeMap (side S) G × X, G) :=
    ⟨fun t => t.2.1 (t.2.2, t.1),
      continuous_snd.fst.eval (continuous_snd.snd.prodMk continuous_fst)⟩
  have h₀ (t) : H (0, t) = p ((ContinuousMap.const _ e) t) :=
    (t.1.pin _ (Or.inr (Or.inl rfl))).trans he.symm
  let u : C(RelativeMap (side S) G × X × I, E) :=
    (hp.liftHomotopy H _ h₀).comp ⟨fun t => (t.2.2, t.1, t.2.1), by fun_prop⟩
  have hu (f z) : p (u (f, z)) = f z :=
    congrFun (hp.liftHomotopy_lifts H _ h₀) (z.2, f, z.1)
  refine ⟨u, hu, fun f => ?_⟩
  have zero (x) : u (f, x, 0) = e := hp.liftHomotopy_zero H _ h₀ (f, x)
  have sx (x : X) (hx : x ∈ S) : (fun t => u (f, x, t)) = fun _ => e :=
    hp.eq_of_comp_eq (by fun_prop) continuous_const
      (funext fun t => (hu f _).trans ((f.pin _ (Or.inl hx)).trans he.symm)) 0 (zero x)
  obtain ⟨a, ha⟩ := hS
  have one : (fun x => u (f, x, 1)) = fun _ => e :=
    hp.eq_of_comp_eq (by fun_prop) continuous_const
      (funext fun x => (hu f _).trans ((f.pin (x, 1) (Or.inr (Or.inr rfl))).trans he.symm))
      a (congrFun (sx a ha) _)
  rintro ⟨x, t⟩ (hx | h)
  · exact congrFun (sx x hx) t
  change t ∈ ({0, 1} : Set I) at h
  rcases h with rfl | rfl
  · exact zero x
  · exact congrFun one x

variable [IsTopologicalGroup G]

/-- A finite quotient does not change these pinned groups. -/
theorem finite_cover [T2Space G]
    [Group E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (p : E →ₜ* G) (hs : Function.Surjective p) (hk : Finite p.ker) :
    Nonempty (RelativeMap side4 E ≃ₜ* RelativeMap side4 G) := by
  have hq : IsQuotientMap p.toMonoidHom :=
    p.continuous.isClosedMap.isQuotientMap p.continuous hs
  have hp : IsCoveringMap p :=
    IsQuotientCoveringMap.isCoveringMap _ _
      (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
        (Set.finite_coe_iff.mp hk).isDiscrete)
  have h3 : 0 ∈ side3 := Or.inr (Or.inl rfl)
  have h4 : 0 ∈ side4 := Or.inl h3
  obtain ⟨u, hu, hu'⟩ := lift_side hp 1 (map_one p) ⟨0, h3⟩
  let F (f : RelativeMap side4 E) : RelativeMap side4 G :=
    ⟨⟨_, p.continuous.comp f.continuous⟩,
      fun x h => (congrArg p (f.pin x h)).trans (map_one p)⟩
  let F' (f : RelativeMap side4 G) : RelativeMap side4 E :=
    ⟨⟨fun x => u (f, x), by fun_prop⟩, hu' f⟩
  exact ⟨{
    toFun := F
    invFun := F'
    map_mul' := fun _ _ => RelativeMap.ext fun _ => map_mul p _ _
    left_inv := fun f => DFunLike.coe_injective
      (hp.eq_of_comp_eq (F' (F f)).continuous f.continuous
        (funext (hu (F f))) 0 (by rw [RelativeMap.pin _ _ h4, RelativeMap.pin _ _ h4]))
    right_inv := fun f => RelativeMap.ext (hu f)
    continuous_toFun := continuous_of_uncurry (p.continuous.comp continuous_eval)
    continuous_invFun := continuous_of_uncurry u.continuous
  }⟩

/-- The pinned circle group is contractible. -/
theorem circle (h : Nonempty (G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ContractibleSpace (RelativeMap side4 G) := by
  obtain ⟨s⟩ := h
  let r : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun x => by
      change x ∈ Metric.sphere 0 1 ↔ _
      simp
  let q := r.trans s.symm
  let q' := q.trans (Homeomorph.mulLeft (q 1)⁻¹)
  let p : ℝ → G := q' ∘ Circle.exp
  have hp : IsCoveringMap p := Circle.isCoveringMap_exp.homeomorph_comp q'
  have pe : p 0 = 1 := by simp [p, q']
  have h3 : 0 ∈ side3 := Or.inr (Or.inl rfl)
  obtain ⟨u, hu, hu'⟩ := lift_side hp 0 pe ⟨0, h3⟩
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨1, ContinuousMap.Homotopic.symm ?_⟩
  have cp := hp.continuous
  let H (t : I) (f : RelativeMap side4 G) : RelativeMap side4 G :=
    ⟨⟨fun x => p (t * u (f, x)), by fun_prop⟩, fun x hx => by
      change p ((t : ℝ) * u (f, x)) = 1
      rw [hu' f x hx, mul_zero, pe]⟩
  refine ⟨⟨⟨fun a => H a.1 a.2, continuous_of_uncurry ?_⟩,
    fun f => RelativeMap.ext fun x => ?_, fun f => RelativeMap.ext fun x => ?_⟩⟩
  · simp only [H, mk_apply, ContinuousMap.coe_mk]
    fun_prop
  · change p (0 * u (f, x)) = 1
    rw [zero_mul, pe]
  · change p (1 * u (f, x)) = f x
    rw [one_mul, hu]

end Yamabe.Continuation.RationalCohomology.RelativeMap

end

end

end OAI
