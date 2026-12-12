module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations

/-!
# A spanning family also cuts

Cf. PeriodRelations.CommonPeriods.Universal (use of pair cover for a tensor
identity). Here use `exists_cover`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open Groups Matrix modelPoints

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL n ℂ)} {e : TensorExpr}
variable {A : Type} [CommRing A] [Algebra ℚ A]

lemma tensor_test (v : e.idx n → ℚ)
    (h : ∀ g ∈ G, (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ v) = algebraMap ℚ ℂ ∘ v)
    (x : modelPoints ℚ G A) :
    (e.eval x.val).val *ᵥ (algebraMap ℚ A ∘ v) = algebraMap ℚ A ∘ v := by
  obtain ⟨P,_,_,p,f,g,rfl,u,j⟩ := exists_cover x
  let a := (e.eval p.val).val *ᵥ (algebraMap ℚ P ∘ v) - algebraMap ℚ P ∘ v
  have test {D : Type} [CommRing D] [Algebra ℚ D] (φ : P →ₐ[ℚ] D) :
      (e.eval (post φ p).val).val *ᵥ (algebraMap ℚ D ∘ v) = algebraMap ℚ D ∘ v ↔
      ∀ i, φ (a i) = 0 := by
    rw [post_val, ← TensorExpr.map_eval, funext_iff]
    refine forall_congr' fun i => ?_
    rw [show a i = _ from Pi.sub_apply _ _ _, map_sub, sub_eq_zero,
        show (algebraMap ℚ P ∘ v) i = algebraMap ℚ P (v i) from rfl, φ.commutes,
        ← AlgHom.coe_toRingHom,
        RingHom.map_mulVec, show (φ : P →+* D) ∘ algebraMap ℚ P ∘ v =
          algebraMap ℚ D ∘ v from funext fun i => φ.commutes _]
    rfl
  rw [test]
  intro i
  have z : a i = 0 := by
    apply j
    intro z
    rw [map_zero]
    exact (test _).mp (by rw [u]; exact h _ z.property) i
  rw [z,map_zero]

public lemma TensorTest.spanning (t : TensorTest G e) {ι : Type}
    (w : ι → e.idx n → ℚ)
    (fixed : ∀ i, ∀ g ∈ G, (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ w i) =
      algebraMap ℚ ℂ ∘ w i)
    (spans : ∀ v, (∀ g ∈ G, (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ v) =
      algebraMap ℚ ℂ ∘ v) → v ∈ Submodule.span ℚ (Set.range w))
    (x : GL n A) :
    x ∈ modelPoints ℚ G A ↔ ∀ i,
      (e.eval x).val *ᵥ (algebraMap ℚ A ∘ w i) = algebraMap ℚ A ∘ w i := by
  refine ⟨fun m i => tensor_test (w i) (fixed i) ⟨_,m⟩, fun h => ?_⟩
  obtain ⟨v,-,f,u⟩ := t
  let j := (Algebra.linearMap ℚ A).compLeft (e.idx n)
  refine (u _).mpr ?_
  refine Submodule.span_induction (p := fun y _ => (e.eval x).val *ᵥ j y = j y)
    ?_ ?_ ?_ ?_ (spans v (fun g => (f _).mp))
  · rintro _ ⟨i,rfl⟩; exact h i
  · rw [map_zero, mulVec_zero]
  · intro _ _ _ _ hx hy; rw [map_add, mulVec_add, hx, hy]
  · intro _ _ _ hx; rw [map_smul, mulVec_smul, hx]

end OAI.NumberTheory.Transcendence.GeometricPeriods
