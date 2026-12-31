module

public import OAI.NumberTheory.Langlands.Jordan.Nullity
public import OAI.NumberTheory.Langlands.Jordan.SemisimplePart
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Semisimple parts and spectra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

open Module End Function

variable {A B : End k V}

omit [FiniteDimensional k V] in
theorem semisimpleAt_of_semisimple (h : A.IsSemisimple) (x : k) :
    SemisimpleAt A x :=
  h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace x

section Perfect
variable [PerfectField k]

theorem ss_eq_of_sub_nilpotent (hc : Commute A B) (hn : IsNilpotent (A - B)) :
    ss A = ss B := by
  have h := ss_add (hc.sub_left (.refl B))
  rwa [sub_add_cancel, ss_eq_zero.mpr hn, zero_add] at h

/-- Powers of A−x on an ss eigenspace. -/
theorem pow_shift_eq {x : k} {v : V} (hv : v ∈ (ss A).eigenspace x) (n : ℕ) :
    ((A - x • (1 : End k V)) ^ n) v = ((A - ss A) ^ n) v := by
  rw [mem_eigenspace_iff] at hv
  have hc := ((commute_ss_self A).symm.sub_right (.refl _))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, ih,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply, LinearMap.sub_apply,
      ← mul_apply (ss A), (hc.pow_right n).eq, mul_apply, hv, map_smul]

theorem eigenspace_ss (A : End k V) (x : k) :
    (ss A).eigenspace x = A.maxGenEigenspace x := by
  apply le_antisymm
  · intro v hv
    rw [mem_maxGenEigenspace]
    obtain ⟨n, hn⟩ := nilpotent_sub A
    exact ⟨n, by rw [pow_shift_eq hv, hn]; rfl⟩
  · intro v hv
    rw [mem_eigenspace_iff]
    exact apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv (commute_ss_self A)
      (semisimple_ss A).isFinitelySemisimple (nilpotent_sub A)

theorem max_ss (A : End k V) (x : k) :
    (ss A).maxGenEigenspace x = A.maxGenEigenspace x :=
  (show _ = _ from semisimpleAt_of_semisimple (semisimple_ss A) x).trans (eigenspace_ss A x)

theorem semisimple_iff_of_splits (hspl : A.charpoly.Splits) :
    A.IsSemisimple ↔ ∀ x, SemisimpleAt A x := by
  refine ⟨semisimpleAt_of_semisimple, fun h => ss_eq_self.mp ?_⟩
  have he : ⊤ ≤ LinearMap.ker (ss A - A) := by
    rw [← iSup_max A hspl]
    refine iSup_le fun x v hv => ?_
    have h₁ : ss A v = x • v := by
      rwa [← mem_eigenspace_iff, eigenspace_ss]
    have h₂ : A v = x • v := by
      rwa [← mem_eigenspace_iff, ← h x]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique he))

theorem roots_ss (A : End k V) : (ss A).charpoly.roots = A.charpoly.roots := by
  classical
  apply Multiset.ext.mpr
  intro x
  simp only [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  rw [max_ss]

end Perfect


private theorem charpoly_aux [IsAlgClosed k] (hc : Commute A B)
    (hn : IsNilpotent (A - B)) : A.charpoly = B.charpoly := by
  have hr : A.charpoly.roots = B.charpoly.roots := by
    rw [← roots_ss, ss_eq_of_sub_nilpotent hc hn, roots_ss]
  rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic,
    hr, ← (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic]

theorem charpoly_eq_of_sub_nilpotent (hc : Commute A B) (hn : IsNilpotent (A - B)) :
    A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (algebraMap k (AlgebraicClosure k)) (RingHom.injective _)
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange]
  let f := End.baseChangeHom k (AlgebraicClosure k) V
  change (f A).charpoly = (f B).charpoly
  have h := hn.map f
  rw [map_sub] at h
  exact charpoly_aux (hc.map f) h

theorem charpoly_ss [PerfectField k] (A : End k V) : (ss A).charpoly = A.charpoly :=
  (charpoly_eq_of_sub_nilpotent (commute_ss_self A) (nilpotent_sub A)).symm

end OAI.NumberTheory.Langlands.Jordan
