module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Level
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Tilt
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Transferring echo relations to the raw matrix
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

open ArithmeticGeometry.Langlands

variable (m : Model ℓ)

open FRep Module.End

variable {I : Type} [Fintype I]

section
variable {B : Type} [Field B] [IsAlgClosed B]

lemma semisimple_relation (X : FRep B G) (g : G) (h : IsSemisimple (X.ρ g))
    (t : I → ℤ) (c : I → B)
    (r : ∀ x ∈ X.roots g, ∑ i, c i * x ^ t i = 1) :
    ∑ i, c i • X.ρ (g ^ t i) = 1 := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← h.iSup_eigenspace_eq_top]
  refine iSup_le fun x v hv ↦ LinearMap.mem_eqLocus.mpr ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  have hx : HasEigenvalue (X.ρ g) x := hasEigenvalue_of_hasEigenvector
    (hasEigenvector_iff.mpr ⟨hv, hv0⟩)
  have root : x ∈ X.roots g :=
    (Polynomial.mem_roots (X.charpoly_monic g).ne_zero).mpr
      ((hasEigenvalue_iff_isRoot_charpoly ..).mp hx)
  have h1 : v = x • X.ρ g⁻¹ v := by
    simpa [← mul_apply, ← map_mul] using congrArg (X.ρ g⁻¹) (mem_eigenspace_iff.mp hv)
  have nz : x ≠ 0 := fun he ↦ hv0 (by simpa [he] using h1)
  have neg : X.ρ g⁻¹ v = x⁻¹ • v := by
    conv_rhs => rw [h1]
    rw [inv_smul_smul₀ nz]
  have hi (j : ℤ) : X.ρ (g ^ j) v = x ^ j • v := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [zpow_add, zpow_one, map_mul, mul_apply, mem_eigenspace_iff.mp hv, map_smul, ih,
        smul_smul, mul_comm, zpow_add₀ nz, zpow_one]
    | pred j ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, mul_apply, neg, map_smul, ih,
        smul_smul, mul_comm, zpow_add₀ nz, zpow_neg_one]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hi, smul_smul,
    ← Finset.sum_smul, r x root, one_smul]
  rfl

lemma matrix_relation {n : ℕ} (f : G →* Mat n B) (g : G)
    (h : IsSemisimple ((ofMatrix f).ρ g))
    (t : I → ℤ) (c : I → B)
    (r : ∀ x ∈ (ofMatrix f).roots g, ∑ i, c i * x ^ t i = 1) :
    ∑ i, c i • f (g ^ t i) = 1 := by
  have e := congrArg (LinearMap.toMatrixAlgEquiv (ofMatrixBasis f))
    (semisimple_relation (ofMatrix f) g h t c r)
  simp only [map_sum, map_smul, map_one] at e
  change (∑ i, c i • (ofMatrix f).toMatrix (ofMatrixBasis f) (g ^ t i)) = _ at e
  rwa [toMatrix_ofMatrixBasis] at e

end

private lemma map_smul_mat {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (x : A) (y : Mat n A) :
    f.mapMatrix (x • y) = f x • f.mapMatrix y :=
  Matrix.ext fun i j ↦ map_mul f x (y i j)

private lemma trace_mat {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (y : Mat n A) :
    f y.trace = (f.mapMatrix y).trace :=
  map_sum f y.diag _

abbrev embed := m.τ.val.comp (integers m.K).subtype

lemma embed_injective : Function.Injective m.embed :=
  m.τ.val.injective.comp Subtype.val_injective

variable {m} {p : Nat.Primes} {M : ℕ}

lemma HasTrace.step {k r} (e : m.HasTrace p k r) (hp : p ∈ m.s.good) :
    (m.label M ((m.step M p) ^ k)).trace = m.red M r := by
  rw [Model.step, ← map_zpow, label_proj]
  let y := m.R (fr p ^ k)
  have eq : (y.trace : m.K) = m.φ r := by
    apply m.τ.val.injective
    rw [← e.local_track hp]
    exact (trace_mat m.embed _).trans (char_ofMatrix
      (m.embed.mapMatrix.toMonoidHom.comp m.R) (fr p ^ k)).symm
  rw [red, ← eq, Word.red_val, trace_mat]
  rfl

variable {b : Ori} {d : ℕ} {t : I → ℤ} {a : I → A}

abbrev chip (m : Model ℓ) (p : Nat.Primes) (b : Ori) (t : I → ℤ) (a : I → A) (i : I) :=
  m.lease p (sign b * t i) (a i)

lemma Echo.step (e : m.Echo M p b t a d) (hp : p ∈ m.s.good) :
    ∑ i, m.red M (m.chip p b t a i) • m.label M ((m.step M p) ^ (sign b * t i)) = 1 := by
  let c (i : I) : integers m.K := ⟨m.φ (m.chip p b t a i), (e.cost i).local_int⟩
  have hi : ∑ i, c i • m.R (fr p ^ (sign b * t i)) = 1 := by
    apply (show Function.Injective m.embed.mapMatrix from Matrix.map_injective m.embed_injective)
    simp only [map_sum, map_smul_mat, map_one]
    exact matrix_relation _ _ (m.ss hp) _ _ (fun x hx ↦ e.local_track hp hx)
  have eq := congrArg (Word.mk (Packet.k M)).mapMatrix hi
  simp only [map_sum, map_smul_mat, map_one] at eq
  rw [← eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Model.step, ← map_zpow, label_proj, ← Word.red_val]
  rfl

lemma HasTrace.label {k r} (e : m.HasTrace p k r) (hp : p ∈ m.s.good)
    {φ} (hc : IsConj (m.step M p) φ) :
    (m.label M (φ ^ k)).trace = m.red M r := by
  obtain ⟨z, rfl⟩ := isConj_iff.mp hc
  rw [conj_zpow, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left,
    e.step hp]

lemma Echo.label (e : m.Echo M p b t a d) (hp : p ∈ m.s.good)
    {φ} (hc : IsConj (m.step M p) φ) :
    ∑ i, m.red M (m.chip p b t a i) • m.label M (φ ^ (sign b * t i)) = 1 := by
  obtain ⟨z, rfl⟩ := isConj_iff.mp hc
  calc
    _ = m.label M z *
       (∑ i, m.red M (m.chip p b t a i) • m.label M ((m.step M p) ^ (sign b * t i))) *
       m.label M z⁻¹ := by
         rw [Finset.mul_sum, Finset.sum_mul]
         refine Finset.sum_congr rfl fun i _ ↦ ?_
         rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, conj_zpow]
    _ = _ := by rw [e.step hp, mul_one, ← map_mul, mul_inv_cancel, map_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
