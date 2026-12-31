module

public import OAI.NumberTheory.Langlands.PeriodFrame
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Tensor and dual of admissible representations

The period tensor is compatible with tensors and duals. A frame dualizes
if the action preserves 1 and multiplication. In the same generality,
tensor products of admissible representations are admissible.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module
open scoped TensorProduct

variable {k E A : Type} [Field k] [Field E] [Algebra k E]
    [CommRing A] [Algebra k A]

local notation "S" => E ⊗[k] A

namespace PT

variable {X Y : Type} [AddCommGroup X] [Module E X]
    [AddCommGroup Y] [Module E Y]

/-- Product into a tensor representation. -/
def tensor : PT k E X A →ₗ[S] PT k E Y A →ₗ[S] PT k E (X ⊗[E] Y) A :=
  TensorProduct.curry
    (TensorProduct.AlgebraTensorModule.distribBaseChange E S X Y).symm.toLinearMap

@[simp] theorem tensor_tmul (x : X) (y : Y) (a b : A) :
    tensor (tmul k E x a) (tmul k E y b) = tmul k E (x ⊗ₜ[E] y) (a * b) := by
  refine (TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul E S x y
    ((1 : E) ⊗ₜ[k] a) ((1 : E) ⊗ₜ[k] b)).trans ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

variable [FiniteDimensional E X]

/-- Duality. -/
def dual : PT k E (Dual E X) A ≃ₗ[S] Dual S (PT k E X A) :=
  (TensorProduct.isBaseChange ..).toDualBaseChange

@[simp] theorem dual_tmul (f : Dual E X) (x : X) (a b : A) :
    dual (tmul k E f a) (tmul k E x b) = (f x) ⊗ₜ[k] (a * b) := by
  let F := dual (tmul k E f a)
  have h : F ((1 : S) ⊗ₜ[E] x) = ((1 : E) ⊗ₜ[k] a) * algebraMap E S (f x) :=
    (TensorProduct.isBaseChange ..).toDualBaseChange_tmul _ _ _
  change F (((1 : E) ⊗ₜ[k] b) ⊗ₜ[E] x) = _
  rw [← mul_one ((1 : E) ⊗ₜ[k] b), ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, h,
    smul_eq_mul, ← mul_assoc, mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    one_mul, mul_one, mul_comm b]

end PT

namespace FRep

variable {G : Type} [Group G] (X Y : FRep E G) {σ : Representation k G A}

theorem diag_tensor (h : PeriodAction σ) (g : G) (x : PT k E X A) (y : PT k E Y A) :
    (X.tensor Y).diag σ g (PT.tensor x y) =
      PT.tensor (X.diag σ g x) (Y.diag σ g y) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, ih, ih']
  | tmul x a =>
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
    | tmul y b => rw [PT.tensor_tmul, diag_tmul, diag_tmul, diag_tmul, PT.tensor_tmul, h.mul]; rfl

theorem dual_diag (h : PeriodAction σ) (g : G)
    (x : PT k E X.dual A) (y : PT k E X A) :
    PT.dual (X.dual.diag σ g x) (X.diag σ g y) = (σ g).baseChange E (PT.dual x y) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' =>
    rw [map_add, map_add, LinearMap.add_apply, ih, ih', map_add, LinearMap.add_apply, map_add]
  | tmul x a =>
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
    | tmul y b =>
      rw [diag_tmul, diag_tmul, PT.dual_tmul, PT.dual_tmul, LinearMap.baseChange_tmul, h.mul]
      let f : Dual E X := x
      change f (X.ρ g⁻¹ (X.ρ g y)) ⊗ₜ[k] _ = _
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl

variable {X Y}

theorem Admissible.tensor (hx : X.Admissible σ) (hy : Y.Admissible σ) (h : PeriodAction σ) :
    (X.tensor Y).Admissible σ := by
  let P := Submodule.span S ((X.tensor Y).periods σ : Set (PT k E (X.tensor Y) A))
  change P = ⊤
  refine top_unique fun z hz => ?_
  clear hz
  let d := (TensorProduct.AlgebraTensorModule.distribBaseChange E S X Y).symm
  obtain ⟨z, rfl⟩ := d.surjective z
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [map_add]; exact P.add_mem ih ih'
  | tmul x y =>
    change PT.tensor x y ∈ P
    induction x using hx.induction with
    | add _ _ ih ih' => rw [map_add, LinearMap.add_apply]; exact P.add_mem ih ih'
    | period _ x hx' =>
      rw [← PT.one_tmul_smul, map_smul, LinearMap.smul_apply]
      refine P.smul_mem _ ?_
      induction y using hy.induction with
      | add _ _ ih ih' => rw [map_add]; exact P.add_mem ih ih'
      | period _ y hy' =>
        rw [← PT.one_tmul_smul, map_smul]
        exact P.smul_mem _ (Submodule.subset_span (show PT.tensor x y ∈ (X.tensor Y).periods σ from
          fun g => by rw [diag_tensor _ _ h, hx' g, hy' g]))

variable {ι : Type} [Finite ι] [DecidableEq ι]

/-- Dual frame. -/
def Frame.dual (c : X.Frame σ ι) (h : PeriodAction σ) : X.dual.Frame σ ι :=
  ⟨c.1.dualBasis.map PT.dual.symm, fun i g => by
    rw [Basis.map_apply]
    refine PT.dual.injective (c.1.ext fun j => ?_)
    rw [show c.1 j = X.diag σ g (c.1 j) from (c.2 j g).symm, X.dual_diag h, c.2 j g,
      LinearEquiv.apply_symm_apply, Basis.dualBasis_apply, Basis.repr_self, Finsupp.single_apply]
    split
    · change (σ g).baseChange E ((1 : E) ⊗ₜ[k] 1) = _
      rw [LinearMap.baseChange_tmul, h.one]
      rfl
    · exact map_zero _⟩

theorem Frame.dual_apply (c : X.Frame σ ι) (h : PeriodAction σ) (i : ι) :
    PT.dual ((c.dual h).val i) = c.1.dualBasis i := by
  simp only [Frame.dual, Basis.map_apply, LinearEquiv.apply_symm_apply]

variable {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Infinite E]

theorem Admissible.dual {e : K →ₐ[k] A} (hx : X.Admissible σ) (h : RegularAction σ e) :
    X.dual.Admissible σ := by
  classical
  obtain ⟨c⟩ := hx.frame h (finBasis E X)
  exact (c.dual h.toPeriodAction).admissible

end FRep
end OAI.NumberTheory.Langlands
