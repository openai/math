module

public import OAI.NumberTheory.Langlands.PeriodFrame
public import OAI.NumberTheory.Langlands.FRep
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Fibers in a period tensor

Simultaneous eigenspaces for a finite field of constants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module
open scoped TensorProduct

variable {k E K : Type} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]

namespace TensorBase

/-- Evaluation homomorphism. -/
def evalAlg (τ : K →ₐ[k] E) : E ⊗[k] K →ₐ[E] E :=
  Algebra.TensorProduct.lift (AlgHom.id ..) τ (fun _ _ => .all ..)

@[simp] theorem evalAlg_tmul (τ : K →ₐ[k] E) (x : E) (a : K) :
    evalAlg τ (x ⊗ₜ[k] a) = x * τ a := rfl

variable [FiniteDimensional k K] [Algebra.IsSeparable k K] [IsAlgClosed E]

theorem evalAlg_ext {x y : E ⊗[k] K} (h : ∀ τ, evalAlg τ x = evalAlg τ y) : x = y := by
  have hi : Function.Injective (evalAlg : (K →ₐ[k] E) → _) := by
    intro σ τ e
    ext a
    simpa using DFunLike.congr_fun e (1 ⊗ₜ[k] a)
  have hli : LinearIndependent E
      (fun τ : K →ₐ[k] E => ((evalAlg τ).toLinearMap : Dual E (E ⊗[k] K))) :=
    (linearIndependent_algHom_toLinearMap ..).comp _ hi
  have hc : Fintype.card (K →ₐ[k] E) = finrank E (Dual E (E ⊗[k] K)) := by
    simp [AlgHom.card]
  have : Nonempty (K →ₐ[k] E) := Fintype.card_pos_iff.mp (by rw [AlgHom.card]; exact finrank_pos)
  apply sub_eq_zero.mp
  rw [← forall_dual_apply_eq_zero_iff E]
  intro f
  have hf := (hli.span_eq_top_of_card_eq_finrank hc).ge (Submodule.mem_top (x := f))
  induction hf using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨τ, rfl⟩
    change evalAlg τ _ = _
    rw [map_sub, h, sub_self]
  | zero => rfl
  | add _ _ _ _ ih ih' => rw [LinearMap.add_apply, ih, ih', add_zero]
  | smul _ _ _ ih => rw [LinearMap.smul_apply, ih, smul_zero]

theorem eval_exists (f : (K →ₐ[k] E) → E) : ∃ x, ∀ τ, evalAlg τ x = f τ := by
  let L := LinearMap.pi fun τ : K →ₐ[k] E => (evalAlg τ).toLinearMap
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [AlgHom.card])).mp
      (fun _ _ h => evalAlg_ext (congrFun h))
  obtain ⟨x, hx⟩ := hs f
  exact ⟨x, congrFun hx⟩

open Classical in
/-- Idempotent. -/
def proj (τ : K →ₐ[k] E) : E ⊗[k] K :=
  (eval_exists (fun σ => if σ = τ then 1 else 0)).choose

theorem eval_proj [DecidableEq (K →ₐ[k] E)] (σ τ : K →ₐ[k] E) :
    evalAlg σ (proj τ) = if σ = τ then 1 else 0 := by
  unfold proj
  convert (eval_exists _).choose_spec σ using 1
  congr 1

theorem sum_proj : ∑ τ : K →ₐ[k] E, proj τ = 1 := by
  classical
  apply evalAlg_ext
  intro σ
  simp [eval_proj]

theorem mul_proj (r : E ⊗[k] K) (τ : K →ₐ[k] E) :
    r * proj τ = evalAlg τ r • proj τ := by
  classical
  apply evalAlg_ext
  intro σ
  rw [map_mul, map_smul, eval_proj]
  split
  · subst σ; rfl
  · rw [mul_zero, smul_zero]

end TensorBase

namespace PT

open TensorBase

variable {X A : Type} [AddCommGroup X] [Module E X] [CommRing A] [Algebra k A]
    (e : K →ₐ[k] A)

local notation "j" => Algebra.TensorProduct.map (AlgHom.id E E) e

theorem smul_fiber {τ : K →ₐ[k] E} {x : PT k E X A}
    (hx : x ∈ fiber k E X e τ) (r : E ⊗[k] K) :
    j r • x = evalAlg τ r • x := by
  induction r using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [map_add, map_add, add_smul, add_smul, ih, ih']
  | tmul b a =>
    rw [evalAlg_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mul_smul, ← hx,
      ← one_tmul_smul, ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable [FiniteDimensional k K] [Algebra.IsSeparable k K] [IsAlgClosed E]

/-- Fiber projection. -/
def project (τ : K →ₐ[k] E) : Module.End E (PT k E X A) :=
  DistribSMul.toLinearMap E _ (j (proj τ))

theorem project_apply (τ : K →ₐ[k] E) (x : PT k E X A) :
    project e τ x = j (proj τ) • x := rfl

theorem project_fiber [DecidableEq (K →ₐ[k] E)] {τ : K →ₐ[k] E} {x : PT k E X A}
    (hx : x ∈ fiber k E X e τ) (σ : K →ₐ[k] E) :
    project e σ x = if τ = σ then x else 0 := by
  rw [project_apply, smul_fiber e hx, eval_proj]
  split <;> simp

theorem project_mem (τ : K →ₐ[k] E) (x : PT k E X A) :
    project e τ x ∈ fiber k E X e τ := by
  intro a
  have hj : (1 : E) ⊗ₜ[k] e a = j (1 ⊗ₜ[k] a) := rfl
  rw [project_apply, ← one_tmul_smul, hj, ← mul_smul, ← map_mul, mul_proj,
    evalAlg_tmul, one_mul, map_smul, smul_assoc]

theorem sum_project (x : PT k E X A) : ∑ τ, project e τ x = x := by
  simp only [project_apply, ← Finset.sum_smul, ← map_sum, sum_proj, map_one, one_smul]

variable {D : Submodule E (PT k E X A)}

theorem project_mem_of_stable
    (h : ∀ a, ∀ x ∈ D, rmul k E X (e a) x ∈ D)
    (τ : K →ₐ[k] E) {x : PT k E X A} (hx : x ∈ D) :
    project e τ x ∈ D := by
  rw [project_apply]
  generalize proj τ = r
  induction r using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [map_add, add_smul]; exact D.add_mem ih ih'
  | tmul b a =>
    have := D.smul_mem b (h a _ hx)
    rw [← one_tmul_smul, ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    exact this

/-- Fiber decomposition of a subspace stable by constants. -/
def equivFiberPi (h : ∀ a, ∀ x ∈ D, rmul k E X (e a) x ∈ D) :
    D ≃ₗ[E] (τ : K →ₐ[k] E) → ↥(D ⊓ fiber k E X e τ) where
  toFun x τ := ⟨project e τ x, project_mem_of_stable e h τ x.property, project_mem _ _ _⟩
  invFun f := ⟨∑ τ, (f τ : PT k E X A), D.sum_mem (fun τ _ => (f τ).property.1)⟩
  left_inv x := Subtype.ext (sum_project e _)
  right_inv f := funext fun τ => Subtype.ext (by
    classical
    change project e τ (∑ σ, (f σ : PT k E X A)) = _
    rw [map_sum]
    simp_rw [fun σ => project_fiber e (f σ).property.2 τ]
    simp)
  map_add' x y := funext fun τ => Subtype.ext (map_add (project e τ) x.val y.val)
  map_smul' a x := funext fun τ => Subtype.ext (map_smul (project e τ) a x.val)

theorem finrank_eq_sum [FiniteDimensional E D]
    (h : ∀ a, ∀ x ∈ D, rmul k E X (e a) x ∈ D) :
    finrank E D = ∑ τ : K →ₐ[k] E, finrank E ↥(D ⊓ fiber k E X e τ) := by
  have (τ : K →ₐ[k] E) : FiniteDimensional E ↥(D ⊓ fiber k E X e τ) :=
    Submodule.finiteDimensional_of_le inf_le_left
  rw [(equivFiberPi e h).finrank_eq, finrank_pi_fintype]

variable {e} [FiniteDimensional E X]

theorem Comparison.finrank_fiber (h : Comparison e D) (τ : K →ₐ[k] E) :
    finrank E ↥(D ⊓ fiber k E X e τ) = finrank E X := by
  classical
  obtain ⟨hfd, hd⟩ := h.dimension
  have he : ∑ σ : K →ₐ[k] E, finrank E ↥(D ⊓ fiber k E X e σ) =
      ∑ _ : K →ₐ[k] E, finrank E X := by
    rw [← finrank_eq_sum e h.const, hd]
    simp [AlgHom.card]
  refine (Finset.sum_eq_sum_iff_of_le ?_).mp he τ (Finset.mem_univ _)
  intro σ _
  obtain ⟨b, hb⟩ := h.basis (finBasis E X)
  let F := D ⊓ fiber k E X e σ
  let v i : F := ⟨project e σ (b i), h.smul (proj σ) (hb i), project_mem _ _ _⟩
  obtain ⟨c, hc⟩ := h.coordinates b hb
  have hs : Submodule.span E (Set.range v) = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨y, hy⟩ := c.surjective ⟨x, x.prop.1⟩
    have hx : x = ∑ i, evalAlg σ (y i) • v i := by
      apply Subtype.ext
      have hxy : (x : PT k E X A) = _ :=
        (congrArg Subtype.val hy.symm).trans (hc y)
      have hproj : project e σ (x : PT k E X A) = x := by
        simpa using project_fiber e x.prop.2 σ
      rw [← hproj, hxy, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [project_apply, ← mul_smul, ← map_mul, mul_comm, mul_proj, map_smul, smul_assoc]
      rfl
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))
  simpa using finrank_le_of_span_eq_top hs

end PT
end OAI.NumberTheory.Langlands
