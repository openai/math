module

public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Jordan decomposition of an invertible matrix over a perfect field

We pass between matrices and endomorphisms and between the additive and multiplicative
forms of the decomposition. We also prove compatibility with field embeddings, useful e.g.
for comparison of Frobenius classes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Polynomial

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]

/-- Semisimplicity of a matrix, acting on columns. -/
def IsSS (A : Matrix n n K) : Prop := Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A)

/-- Unipotence. -/
def IsUnip (g : GL n K) : Prop := IsNilpotent (g.val - 1)

/-- A group of unipotent matrices. -/
def Unipotent (G : Subgroup (GL n K)) : Prop := ∀ ⦃g⦄, g ∈ G → IsUnip g

private abbrev matEnd : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'

theorem isSS_iff_exists_annihilator {A : Matrix n n K} :
    IsSS A ↔ ∃ p : K[X], Squarefree p ∧ aeval A p = 0 := by
  change Module.End.IsSemisimple (matEnd A) ↔ _
  constructor
  · intro h
    refine ⟨_, h.minpoly_squarefree, matEnd.injective ?_⟩
    rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
  · rintro ⟨p, hp, h⟩
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    rw [aeval_algHom_apply, h, map_zero]

theorem isSS_one : IsSS (1 : Matrix n n K) := by
  change Module.End.IsSemisimple (matEnd (1 : Matrix n n K))
  rw [map_one]
  exact Module.End.isSemisimple_id

theorem isUnip_one : IsUnip (1 : GL n K) := by simp [IsUnip]

theorem IsSS.map [PerfectField K] {A : Matrix n n K} (h : IsSS A) (σ : K →+* L) :
    IsSS (A.map σ) := by
  obtain ⟨p, hp, h⟩ := isSS_iff_exists_annihilator.mp h
  have hc : (algebraMap L (Matrix n n L)).comp σ =
      σ.mapMatrix.comp (algebraMap K (Matrix n n K)) := by
    ext a i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  refine isSS_iff_exists_annihilator.mpr
    ⟨p.map σ, ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree, ?_⟩
  change aeval (σ.mapMatrix A) _ = _
  rw [← map_aeval_eq_aeval_map hc, h, map_zero]

theorem IsUnip.map {g : GL n K} (h : IsUnip g) (σ : K →+* L) :
    IsUnip (GeneralLinearGroup.map σ g) := by
  have hn := IsNilpotent.map h σ.mapMatrix
  rw [map_sub, map_one] at hn
  exact hn

section Perfect
variable [PerfectField K]

/-- Additive matrix Jordan decomposition. -/
theorem matrix_additive_jordan_exists (A : Matrix n n K) :
    ∃ S : Matrix n n K, IsSS S ∧ IsNilpotent (A - S) ∧ Commute A S := by
  obtain ⟨N, -, S, hSm, hN, hS, h⟩ := Module.End.exists_isNilpotent_isSemisimple
    (f := matEnd A)
  have hNS : matEnd A - S = N := sub_eq_iff_eq_add.mpr h
  refine ⟨matEnd.symm S, ?_, ?_, ?_⟩
  · change Module.End.IsSemisimple (matEnd (matEnd.symm S))
    simpa only [AlgEquiv.apply_symm_apply] using hS
  · rw [← hNS] at hN
    simpa using hN.map matEnd.symm
  · have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hSm (.refl _)
    simpa using hc.map matEnd.symm

theorem matrix_additive_jordan_unique {A S T : Matrix n n K}
    (hs : IsSS S) (hns : IsNilpotent (A - S)) (hcs : Commute A S)
    (ht : IsSS T) (hnt : IsNilpotent (A - T)) (hct : Commute A T) : S = T := by
  apply matEnd.injective
  refine (Module.End.isNilpotent_isSemisimple_unique (hns.map matEnd) hs (hnt.map matEnd) ht
    ((hcs.sub_left (.refl _)).map matEnd) ((hct.sub_left (.refl _)).map matEnd) ?_).2
  simp

theorem exists_ssPart (g : GL n K) :
    ∃ s : GL n K, IsSS s.val ∧ IsNilpotent (g.val - s.val) ∧ Commute g s := by
  obtain ⟨S, hs, hn, hc⟩ := matrix_additive_jordan_exists g.val
  have hu : IsUnit S := by
    have := hn.neg.isUnit_add_right_of_commute g.isUnit
      (((Commute.refl _).sub_left hc.symm).neg_left)
    simpa using this
  exact ⟨hu.unit, hs, hn, Commute.units_val_iff.mp hc⟩

/-- Semisimple part. -/
def ssPart (g : GL n K) : GL n K := (exists_ssPart g).choose

/-- Unipotent part. -/
def uPart (g : GL n K) : GL n K := (ssPart g)⁻¹ * g

theorem isSS_ssPart (g : GL n K) : IsSS (ssPart g).val :=
  (exists_ssPart g).choose_spec.1

theorem isNilpotent_sub_ssPart (g : GL n K) : IsNilpotent (g.val - (ssPart g).val) :=
  (exists_ssPart g).choose_spec.2.1

theorem commute_ssPart (g : GL n K) : Commute g (ssPart g) :=
  (exists_ssPart g).choose_spec.2.2

theorem isUnip_uPart (g : GL n K) : IsUnip (uPart g) := by
  have := (((commute_ssPart g).symm.units_val.sub_right (.refl _)).units_inv_left).isNilpotent_mul_left
    (isNilpotent_sub_ssPart g)
  simpa [mul_sub, IsUnip, uPart] using this

theorem commute_parts (g : GL n K) : Commute (ssPart g) (uPart g) :=
  (Commute.refl _).inv_right.mul_right (commute_ssPart g).symm

theorem ssPart_mul_uPart (g : GL n K) : ssPart g * uPart g = g := mul_inv_cancel_left _ _

theorem jordan_unique {g s u : GL n K} (hs : IsSS s.val) (hu : IsUnip u) (h : Commute s u)
    (he : s * u = g) :
    ssPart g = s ∧ uPart g = u := by
  subst g
  have he : ssPart (s * u) = s := by
    apply Units.ext
    refine matrix_additive_jordan_unique (isSS_ssPart _) (isNilpotent_sub_ssPart _)
      (commute_ssPart _).units_val hs ?_ (((Commute.refl _).mul_left h.symm).units_val)
    simpa [mul_sub] using (h.units_val.sub_right (.one_right _)).isNilpotent_mul_left hu
  exact ⟨he, by rw [uPart, he, inv_mul_cancel_left]⟩

theorem IsSS.ssPart_eq {g : GL n K} (h : IsSS g.val) :
    ssPart g = g :=
  (jordan_unique h isUnip_one (.one_right _) (mul_one _)).1

theorem IsUnip.ssPart_eq {g : GL n K} (h : IsUnip g) :
    ssPart g = 1 :=
  (jordan_unique (g := g) (s := 1) isSS_one h (.one_left _) (one_mul _)).1

theorem IsUnip.eq_one_of_isSS {g : GL n K} (h : IsUnip g) (hs : IsSS g.val) :
    g = 1 :=
  hs.ssPart_eq.symm.trans h.ssPart_eq

theorem ssPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    ssPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (ssPart g) := by
  refine (jordan_unique (s := GeneralLinearGroup.map σ (ssPart g))
    ((isSS_ssPart g).map σ) ((isUnip_uPart g).map σ)
    ((commute_parts g).map (GeneralLinearGroup.map σ)) ?_).1
  rw [← map_mul, ssPart_mul_uPart]

theorem uPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    uPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (uPart g) := by
  rw [uPart, uPart, map_mul, map_inv, ssPart_map]

end Perfect

end OAI.NumberTheory.Transcendence.Groups
