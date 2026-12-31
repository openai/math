module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Restriction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Unitary frames for finite coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.RAct

open scoped InnerProductSpace

variable {Γ E : Type} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (r : RAct Γ E)

/-- A choice of invariant Hermitian metric and orthonormal coordinates. -/
structure Frame where
  d : ℕ
  e : E ≃L[ℂ] EuclideanSpace ℂ (Fin d)
  ip (g x y) : ⟪e (r g x), e (r g y)⟫_ℂ = ⟪e x, e y⟫_ℂ

def restrictTo {S : Submodule ℂ E} (h : r.Stable S) : RAct Γ S where
  run g := (r g).restrict (fun x => h g x)
  start x := Subtype.ext (r.start x.val)
  step _ _ x := Subtype.ext (r.step _ _ x.val)

variable [FiniteDimensional ℂ E]

private abbrev rep : FRep ℂ Γ :=
  FRep.of (W := E) {
    toFun g := (r g⁻¹).toLinearMap
    map_one' := by ext; simp [r.start]
    map_mul' := by intros; ext; simp [r.step] }

lemma frame_iff : Nonempty r.Frame ↔ ∀ x, x ∈ r.zone := by
  constructor
  · rintro ⟨f⟩ x
    have h : Bound (fun g => f.e (r g x)) := by
      refine ⟨‖f.e x‖, fun g => ?_⟩
      dsimp only
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), f.ip,← norm_eq_sqrt_re_inner]
    rw [mem_zone]
    simpa using h.map f.e.symm.toContinuousLinearMap
  · intro h
    let : TopologicalSpace Γ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    have k : r.rep.UNITARY := by
      refine r.rep.UNITARY_iff.mpr ⟨fun _ _ => continuous_of_discreteTopology,fun x l => ?_⟩
      change E →ₗ[ℂ] ℂ at l
      obtain ⟨c,hc⟩ := Bound.map (h x) l.toContinuousLinearMap
      exact ⟨c,fun g => hc g⁻¹⟩
    obtain ⟨Y,⟨p⟩⟩ := k
    let q : E ≃ₗ[ℂ] Y.Space := p.toLinearEquiv
    let e := q.toContinuousLinearEquiv
    have he g x : e (r g x) = Y.act g⁻¹ (e x) := by
      conv_lhs => rw [← inv_inv g]
      exact DFunLike.congr_fun (p.1.2 g⁻¹) x
    exact ⟨Y.dim,e,fun g x y => by rw [he,he,Y.inner_act_act]⟩

/-- The bounded zone is the maximal unitarizable subrepresentation. -/
theorem unitary_zone :
    r.Stable r.zone ∧
    ∀ S (h : r.Stable S), (Nonempty (r.restrictTo h).Frame ↔ S ≤ r.zone) :=
  ⟨fun g _ hx => r.zone_closed_under g hx, fun _ _ =>
    (frame_iff _).trans ⟨fun k x hx => k ⟨x,hx⟩,fun k x => k x.prop⟩⟩

theorem frame_compact [TopologicalSpace Γ] [CompactSpace Γ]
    (h : ∀ x, Continuous (fun g => r g x)) :
    Nonempty r.Frame :=
  r.frame_iff.mpr fun x =>
    Tight.bound ⟨_, isCompact_range (h x),fun _ => Set.mem_range_self _⟩

namespace Frame

variable {r} (t : r.Frame)
section
omit [FiniteDimensional ℂ E]

def basis : Module.Basis (Fin t.d) ℂ E :=
  (EuclideanSpace.basisFun _ _).toBasis.map t.e.symm.toLinearEquiv

/-- Riesz isomorphism, identifying the conjugate coefficient with the dual. -/
def riesz : E ≃SL[starRingEnd ℂ] (E →L[ℂ] ℂ) :=
  (t.e.trans (InnerProductSpace.toDual ℂ _).toContinuousLinearEquiv).trans
    (t.e.symm.arrowCongr (.refl _ _))

lemma riesz_apply (x y) : t.riesz x y = ⟪t.e x,t.e y⟫_ℂ := rfl

lemma riesz_run (g x) : t.riesz (r g x) = r.dual g (t.riesz x) := by
  ext y
  rw [dual_run,riesz_apply,riesz_apply]
  simpa only [← r.step,inv_mul_cancel,r.start] using t.ip g x (r g⁻¹ y)

lemma riesz_symm_run (g x) : t.riesz.symm (r.dual g x) = r g (t.riesz.symm x) := by
  apply t.riesz.injective
  rw [riesz_run,t.riesz.apply_symm_apply,t.riesz.apply_symm_apply]

lemma riesz_basis (i x) : t.riesz (t.basis i) x = t.basis.repr x i := by
  simp [basis,riesz_apply,EuclideanSpace.inner_single_left]

end

include t

lemma tight (x) : Tight (fun g => r g x) := by
  obtain ⟨c,h⟩ := r.frame_iff.mp ⟨t⟩ x
  let := FiniteDimensional.proper ℂ E
  exact ⟨_, isCompact_closedBall (0:E) c,
    fun g => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h g)⟩

lemma dual_tight (x) : Tight (fun g => r.dual g x) := by
  obtain ⟨x,rfl⟩ := t.riesz.surjective x
  simp only [← t.riesz_run]
  exact (t.tight x).map t.riesz.continuous

end Frame

end OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
