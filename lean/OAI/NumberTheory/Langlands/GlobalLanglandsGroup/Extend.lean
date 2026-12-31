module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Bounded-range and dualization helpers
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

private structure Idx where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  key : ClosureHom ℚ F

attribute [local instance] Idx.field Idx.nf

/-- Families through the rank bound, for one field, can always be packaged
as `HasCoeff`. In particular a theorem quantifying over such packages,
with hypotheses only in that field through that rank, really only needs
the construction of forward coefficients through that rank. -/
theorem exists_hasCoeff (N : ℕ∞)
    (f : ∀ {n : ℕ} [NeZero n], n ≤ N → UCusp F n → URep.Class (ZF K ι)) :
    ∃ _ : HasCoeff K, ∀ {n : ℕ} [NeZero n] (h : n ≤ N) (π : UCusp F n),
      coeff K ι π = f h π := by
  classical
  let i : Idx := { F, key := ι }
  let C (j : Idx) := ∀ n, UCusp j.F n → URep.Class (ZF K j.key)
  let defaultF : ∀ j, C j := fun _ _ _ ↦ 0
  let ci : C i := fun n π ↦ if _hn : NeZero n then if h : n ≤ N then f h π else 0 else 0
  let g := Function.update defaultF i ci
  refine ⟨⟨fun {F} _ _ k {n} ↦ g { F, key := k } n⟩, ?_⟩
  intro n hn h π
  change g i n π = _
  have eq : g i = ci := Function.update_self ..
  rw [eq]
  dsimp only [ci]
  rw [dite_eq_left hn, dite_eq_left h]

variable {K ι} [HasCoeff K] {N : ℕ∞}

/-- In the arithmetic orientation of the paper, the assignment is dual of `coeff`.
This does not change bijectivity of the assignment. -/
theorem CorrTo.dual_bijection (hc : CorrTo K ι N) {n : ℕ} [NeZero n] (h : n ≤ N) :
    (∀ π : UCusp F n, (coeff K ι π).dual.Simple ∧ (coeff K ι π).dual.dim = n) ∧
    Function.Injective (fun π : UCusp F n ↦ (coeff K ι π).dual) ∧
    (∀ x : URep.Class (ZF K ι), x.Simple → x.dim = n →
      ∃ π : UCusp F n, (coeff K ι π).dual = x) := by
  refine ⟨fun π ↦ by simp [hc.simple h, hc.dim h], ?_, ?_⟩
  · intro π π' e
    exact hc.injective h (by simpa using congrArg URep.Class.dual e)
  · intro x xs xd
    obtain ⟨π, e⟩ := hc.surjective h x.dual (by simpa) (by simpa)
    exact ⟨π, by rw [e, x.dual_dual]⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
