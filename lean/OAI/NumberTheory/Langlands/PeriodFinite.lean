module

public import OAI.NumberTheory.Langlands.PeriodConstants
import OAI.NumberTheory.Langlands.TensorBase
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finiteness of period modules

For arbitrary representations (not assumed admissible). Aggregate
all conjugates of the periods, so the constants field drops to k.
Coefficient operators then show independence over E implies
independence of the aggregated periods over the period tensor base ring.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Function
open scoped TensorProduct

variable {k E G J A : Type} [Field k] [Field E] [Algebra k E]
    [Group G] [Group J] [Field A] [Algebra k A]
    {σ : Representation k G A}

local notation "S" => E ⊗[k] A

/-- Tuples of periods are independent over S if independent over E. -/
private theorem independent
    (hr : RegularAction σ (Algebra.ofId k A))
    {X Q : Type} [AddCommGroup X] [Module E X]
    {ι : Type} (v : ι → Q → PT k E X A)
    (hv : LinearIndependent E v)
    (ht : ∀ g : G, ∃ T : Module.End E (Q → PT k E X A),
      (∀ i, T (v i) = v i) ∧
      ∀ a x, T (fun q => PT.rmul k E X a (x q)) =
        fun q => PT.rmul k E X (σ g a) (T x q)) :
    LinearIndependent S v := by
  let := PT.rightModule k E X A
  have : IsScalarTower k A (PT k E X A) := ⟨fun c a x => by
    change PT.rmul k E X (c • a) x = c • _
    rw [Algebra.smul_def, PT.rmul_mul, LinearMap.comp_apply, PT.rmul_algebraMap]
    rfl⟩
  choose T hTv hT using ht
  rw [linearIndependent_iff']
  intro s f he j hj
  apply (TensorProduct.comm k E A).injective
  rw [map_zero]
  apply TensorBase.coeff_ext
  intro L
  rw [map_zero]
  obtain ⟨P, hP⟩ := PeriodAux.semiperiod_operator (K := k) (fun g => σ g)
    (fun g => (T g).restrictScalars k) (fun (_ : Unit) _ => 1)
    (fun g a x => hT g a x)
    (fun _ _ ha hx => (smul_eq_zero.mp hx).resolve_left ha)
    (by
      intro i j a b _ hb e
      simp only [mul_one] at e
      obtain ⟨c, hc⟩ := hr.frac _ _ hb e
      exact ⟨rfl, c, by rw [hc, Algebra.smul_def]; rfl⟩)
    (fun _ => L)
  have hp (r : S) i :
      P (r • v i) = TensorBase.coeff L (TensorProduct.comm k E A r) • v i := by
    induction r using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [add_smul, map_add, ih, ih', map_add, map_add, add_smul]
    | tmul e a =>
      have eq : e ⊗ₜ[k] a • v i = a • (e • v i) := by
        rw [← mul_one e, ← smul_eq_mul, ← TensorProduct.smul_tmul', smul_assoc, smul_eq_mul,
          mul_one, smul_comm e (1 ⊗ₜ[k] a)]
        exact funext fun q => PT.one_tmul_smul k E a _
      rw [eq, hP () (e • v i), TensorProduct.comm_tmul, TensorBase.coeff_tmul,
        smul_assoc]
      intro g
      change T g (e • v i) = _
      rw [map_smul, hTv, one_smul]
  apply linearIndependent_iff'.mp hv s
    (fun i => TensorBase.coeff L (TensorProduct.comm k E A (f i))) _ j hj
  simp_rw [← hp, ← map_sum, he, map_zero]

namespace FRep

/-- Periods are finite-dimensional, also after finite-index restriction. -/
public theorem finite_periods (hr : RegularAction σ (Algebra.ofId k A))
    (X : FRep E J) (i : J →* G) [Finite (G ⧸ i.range)] :
    FiniteDimensional E (X.periods (σ.comp i)) := by
  let Q := G ⧸ i.range
  let D := X.periods (σ.comp i)
  let b := Module.Free.chooseBasis E D
  let r (q : Q) : G := q.out
  let f (q : Q) : Module.End E (PT k E X A) := PT.map LinearMap.id (σ (r q))
  let F := (LinearMap.pi f) ∘ₗ D.subtype
  have hinj : Injective F := by
    let q : Q := (1 : G)
    have hs : Injective (σ (r q)) := (hr.toPeriodAction.alg (r q)).injective
    intro x y h
    exact Subtype.ext (PT.map_injective (f := LinearMap.id) injective_id hs (congrFun h q))
  have hli := b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hinj)
  have : Nontrivial (E ⊗[k] A) := by
    refine ⟨(1 : E) ⊗ₜ[k] (1 : A), 0, fun eq => ?_⟩
    have := congrArg (PT.lid k E A).symm eq
    simp at this
  suffices LinearIndependent S (F ∘ b) by
    have := this.finite
    exact Module.Finite.of_basis b
  refine independent hr _ hli fun g => ?_
  let q' (q : Q) := g⁻¹ • q
  have hex (q : Q) : ∃ j, r q * i j = g * r (q' q) := by
    have he : (r q : Q) = ((g * r (q' q) : G) : Q) := by
      change _ = g • (r (q' q) : Q)
      have he' (q : Q) : (r q : Q) = q := q.out_eq
      rw [he', he']
      exact (smul_inv_smul g q).symm
    obtain ⟨j, hj⟩ := QuotientGroup.eq.mp he
    exact ⟨j, by rw [hj, mul_inv_cancel_left]⟩
  choose j hj using hex
  let T (q : Q) : Module.End E (PT k E X A) := PT.map (X.ρ (j q)) (σ g)
  refine ⟨LinearMap.pi (fun q => T q ∘ₗ LinearMap.proj (q' q)), ?_, ?_⟩
  · intro l
    funext q
    let x : PT k E X A := b l
    change PT.map _ _ (f (q' q) x) = f q x
    have ht : PT.map (X.ρ (j q)) (σ (i (j q))) x = x := (b l).prop (j q)
    suffices T q (f (q' q) x) = f q (PT.map (X.ρ (j q)) (σ (i (j q))) x) by
      rw [ht] at this; exact this
    unfold T f
    rw [PT.map_map, PT.map_map, LinearMap.comp_id, LinearMap.id_comp,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hj]
  · intro a x
    funext q
    exact PT.map_rmul _ (hr.toPeriodAction.alg g) _ _

public theorem finiteDdR [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] E] (X : FRep E G) {i : G →* Gp p} (hi : IsOpen (Set.range i)) :
    FiniteDimensional E (X.DdR i) := by
  have := i.range.quotient_finite_of_isOpen hi
  let j := MonoidHom.id (Gp p)
  have hj : IsOpen (Set.range j) := by
    change IsOpen (Set.range id); rw [Set.range_id]; exact isOpen_univ
  have hr := BdR.regular hj
  refine finite_periods (σ := BdR.rep j) ?_ X i
  refine ⟨hr.toPeriodAction, hr.domain, fun c g => ?_, fun a b hb h => ?_⟩
  · exact (hr.toPeriodAction.alg g).commutes c
  · obtain ⟨c, hc⟩ := hr.frac a b hb h
    obtain ⟨t, ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed c.val).mpr
      (mem_fixedBase.mp c.prop)
    refine ⟨t, ?_⟩
    rw [hc, BdR.base_apply, ← ht, ← IsScalarTower.algebraMap_apply]
    rfl

end FRep
end OAI.NumberTheory.Langlands
