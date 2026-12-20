module
public import OAI.NumberTheory.ShaFiniteness.Twist.Fixer
public import OAI.NumberTheory.ShaFiniteness.Adelic.Conjugate
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Span on embeddings and trace descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits
open NumberField Module

variable {K : Amb} [NumberField K]

def archLift (σ : Arch K) : AutC :=
  (embC_surjective K σ.toRatAlgHom).choose

lemma archLift_apply (σ : Arch K) (x : K) : archLift σ x = σ x :=
  DFunLike.congr_fun (embC_surjective K σ.toRatAlgHom).choose_spec x

variable {X : Type*} {act : AutC → X → X} {f : X → ℂ}

def traceFn (act : AutC → X → X) (f : X → ℂ) (x : K) : X → ℂ :=
  ∑ σ : Arch K, σ x • conjFn act (archLift σ) f

omit [NumberField K] in
lemma Covariant.conj_eq (hm : ∀ g h x, act (g*h) x = act g (act h x))
    (hf : Covariant act K f) (g h : AutC) (he : ∀ x : K, g x = h x) :
    conjFn act g f = conjFn act h f := by
  have t : h⁻¹ * g ∈ fixer K :=
    mem_fixer_iff.mpr (fun x hx => (he ⟨x,hx⟩).symm)
  conv => lhs; rw [← mul_inv_cancel_left h g]
  rw [conjFn_mul act hm,hf.conj t]

lemma Covariant.trace (hm : ∀ g h x, act (g*h) x = act g (act h x))
    (hf : Covariant act K f) (x : K) :
    Covariant act ⊥ (traceFn act f x) := by
  refine covariant_iff_conj.mpr (fun g _ => ?_)
  let e : Arch K ≃ Arch K :=
    { toFun := g.toRingHom.comp
      invFun := g.symm.toRingHom.comp
      left_inv := fun _ => RingHom.ext fun _ => g.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => g.apply_symm_apply _ }
  rw [traceFn,conjFn_sum]
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  rw [conjFn_smul, ← conjFn_mul act hm,
    hf.conj_eq hm _ (archLift (e σ)) (fun y => by
      change g (archLift σ y) = _
      rw [archLift_apply,archLift_apply];rfl)]
  rfl

lemma Covariant.of_trace_mem (hm : ∀ g h x, act (g*h) x = act g (act h x))
    (ho : ∀ x, act 1 x = x)
    (hf : Covariant act K f) {S : Set K} (hS : Submodule.span ℚ S = ⊤)
    {V : Submodule ℂ (X → ℂ)}
    (h : ∀ x ∈ S, traceFn act f x ∈ V) :
    f ∈ V := by
  classical
  let σ₀ : Arch K := K.val.toRingHom
  let L : (Arch K → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun a => ∑ σ, a σ • conjFn act (archLift σ) f
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [smul_smul,Finset.smul_sum] }
  have t : ⊤ ≤ V.comap L := by
    let W := (V.comap L).restrictScalars ℚ
    let φ := (canonicalEmbedding K).toRatAlgHom.toLinearMap
    have hw : ⊤ ≤ W.comap φ := by
      rw [← hS, Submodule.span_le]
      exact fun x hx => h x hx
    rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [canonicalEmbedding.latticeBasis_apply]
    exact hw Submodule.mem_top
  have hz := hf.conj_eq hm (archLift σ₀) 1 (fun y => by rw [archLift_apply];rfl)
  rw [conjFn_one act ho] at hz
  have := t (Submodule.mem_top (x := (Pi.single σ₀ 1)))
  simpa [L,Pi.single_apply,hz] using this

end OAI.NumberTheory.ShaFiniteness
