module

public import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.Chevalley

/-!
# The semisimple coefficient ring

A characteristic-zero algebra B of functions on G; the algebra of continuous
semisimple matrix coefficients, each function representable by a single coefficient.
We need its elementary Hopf-style property: no nonzero proper right-shift-stable ideal.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {K G : Type} [Field K] [Group G]
  [TopologicalSpace K] [TopologicalSpace G]
  [IsTopologicalRing K] [CharZero K]

open scoped TensorProduct

variable (K G) in
/-- Continuous semisimple matrix coefficient algebra B. -/
def heart : Subalgebra K (G → K) where
  carrier := {f | ∃ X : FRep K G, X.IsContinuous ∧ X.Semisimple ∧
    ∃ v : X, ∃ l : Dual K X, ∀ g, l (X.ρ g v) = f g}
  algebraMap_mem' c := by
    exact ⟨1, isContinuous_one, semisimple_one, c, LinearMap.id, fun _ => rfl⟩
  add_mem' := by
    rintro f u ⟨X, c, s, x, l, h⟩ ⟨Y, d, t, y, m, k⟩
    exact ⟨X.prod Y, c.prod d, s.prod t, (x, y), l.coprod m, fun g => congrArg₂ (· + ·) (h g) (k g)⟩
  mul_mem' := by
    rintro f u ⟨X, c, s, x, l, h⟩ ⟨Y, d, t, y, m, k⟩
    refine ⟨X.tensor Y, c.tensor d, s.tensor t, x ⊗ₜ y,
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ l m), fun g => ?_⟩
    rw [ρ_tensor, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    exact congrArg₂ (· * ·) (h g) (k g)

local notation "B" => heart K G

variable {f : G → K} {U : FRep K G}

theorem heart_cont (hf : f ∈ B) : Continuous f :=
  let ⟨_, c, _, x, l, h⟩ := hf
  (c x l).congr h

theorem heart_coeff (c : U.IsContinuous) (s : U.Semisimple) (x : U) (l : Dual K U) :
    (fun g => l (U.ρ g x)) ∈ B := ⟨U, c, s, x, l, fun _ => rfl⟩

theorem heart_inv_coeff [ContinuousInv G]
    (c : U.IsContinuous) (s : U.Semisimple) (x : U) (l : Dual K U) :
    (fun g => l (U.ρ (g⁻¹) x)) ∈ B :=
  heart_coeff c.dual s.dual l (Dual.eval K U x)

theorem heart_finite (hf : f ∈ B) : FiniteTranslates f :=
  let ⟨_, _, _, _, _, h⟩ := hf
  .of_coeff _ _ _ h

theorem heart_semisimple (hf : f ∈ B) :
    (translateRep (heart_finite hf)).Semisimple := by
  obtain ⟨_, _, s, _, _, h⟩ := hf
  exact (translateRep_subquotient _ _ _ h _).semisimple s

theorem heart_shift (hf : f ∈ B) (g : G) : rightTranslate g f ∈ B := by
  obtain ⟨X, c, s, x, l, h⟩ := hf
  refine ⟨X, c, s, X.ρ g x, l, fun t => ?_⟩
  rw [rightTranslate_apply, ← h, map_mul, End.mul_apply]

/-- Right translation on B. -/
def shift (g : G) : B →+* B where
  toFun b := ⟨_, heart_shift b.property g⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable [IsTopologicalGroup G]

/-- A right-translation-stable ideal in B containing a nonzero element contains 1. -/
theorem saturation (I : Ideal B)
    (hI : ∀ (x : B), x ∈ I → ∀ g : G, shift g x ∈ I)
    {a : B} (ha : a ∈ I) (hz : a ≠ 0) : 1 ∈ I := by
  let h := heart_finite a.property
  let U := translateRep h
  have c : U.IsContinuous := h.isContinuous_iff.mpr (heart_cont a.property)
  have s : U.Semisimple := heart_semisimple a.property
  let φ : U →ₗ[K] B := LinearMap.codRestrict (B).toSubmodule
    (translateSpan a.val).subtype
    (fun x => (translateSpan_le.mpr (heart_shift a.property)) x.property)
  have i (x) : φ x ∈ I := by
    have : ⊤ ≤ (I.restrictScalars K).comap φ := by
      rw [← h.span_vec, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact hI a ha g
    exact this (show x ∈ (⊤ : Submodule K U) from Submodule.mem_top)
  -- Choose y with y(1) = 1.
  obtain ⟨t, ht⟩ : ∃ t, a.val t ≠ 0 := Function.ne_iff.mp
    (show a.val ≠ 0 by exact fun e => hz (Subtype.ext e))
  let y : U := (a.val t)⁻¹ • U.ρ t h.vec
  have hy : h.ev 1 y = 1 := by
    unfold y U
    rw [map_smul, h.ev_one_ρ_vec, smul_eq_mul, inv_mul_cancel₀ ht]
  -- For each g, expand R_{g⁻¹} y in a basis, then evaluate at g.
  let v := finBasis K U
  let coeff j : B := ⟨_, heart_inv_coeff c s y (v.coord j)⟩
  suffices 1 = ∑ j, coeff j * φ (v j) by
    rw [this]
    exact I.sum_mem fun j _ => I.mul_mem_left _ (i _)
  refine Subtype.ext (funext fun g => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  have e := h.ev_ρ (g⁻¹) g y
  rw [mul_inv_cancel, hy, ← v.sum_repr (U.ρ (g⁻¹) y)] at e
  simp only [map_sum, map_smul] at e
  exact e.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
