module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Splice
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The basic split reels: trivial, natural and Lie

In `ad`, each wire contributes its n × n matrix units,
with the conjugation action.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open _root_.Matrix Gauge
open scoped Kronecker

variable {n : ℕ} {E : Type} [DecidableEq E]
  (O : Type) [CommRing O]

/-- Trivial summand with any basis set. -/
def idle (I : Type) [Fintype I] [DecidableEq I] :
    Reel (0 : Weights n E I) O where
  rep _ := 1
  natural _ g _ := (map_one g.mapMatrix).symm
  peg_law f e k u := by simp

omit [DecidableEq E] in
lemma balanced_idle (I : Type) : Balanced (0 : Weights n E I) :=
  fun _ _ _ => ⟨.refl _, fun _ _ => rfl⟩

def basisWeight (a : E) : Weights n E (Fin n) :=
  fun i e k => if a = e ∧ i = k then 1 else 0

lemma peg_basis {R : Type} [CommRing R] (a e : E) (k : Fin n) (u : Rˣ) :
    matrix (peg e k u) a =
      diagonal (fun i => (u ^ basisWeight a i e k).val) := by
  rw [matrix_peg]
  congr 1; funext i
  unfold basisWeight
  split_ifs <;> simp

def standard (a : E) : Reel (basisWeight (n := n) a) O where
  rep _ := (Pi.evalMonoidHom _ a).comp matrix
  natural _ _ _ := rfl
  peg_law _ := peg_basis a

def rootWeight (a : E) : Weights n E (Fin n × Fin n) :=
  fun i e k => basisWeight a i.1 e k - basisWeight a i.2 e k

lemma peg_basis_inv {R : Type} [CommRing R] (a e : E) (k : Fin n) (u : Rˣ) :
    matrix ((peg e k u)⁻¹) a =
      diagonal (fun i => (u ^ (-basisWeight a i e k)).val) := by
  change diagonal (fun i => ((if a = e ∧ i = k then u else 1)⁻¹).val) = _
  congr 1; funext i
  unfold basisWeight
  split_ifs <;> simp

def adOne (a : E) : Reel (rootWeight (n := n) a) O where
  rep _ := {
    toFun x := matrix x a ⊗ₖ (matrix (x⁻¹) a)ᵀ
    map_one' := by simp
    map_mul' x y := by rw [mul_inv_rev, map_mul, map_mul,
      Pi.mul_apply, Pi.mul_apply, transpose_mul, mul_kronecker_mul] }
  natural f g x := by
    ext i j
    exact (map_mul g (matrix x a i.1 j.1) (matrix (x⁻¹) a j.2 i.2)).symm
  peg_law f e k u := by
    change matrix (_ : Gauge n E _) a ⊗ₖ (matrix _ a)ᵀ = _
    rw [peg_basis, peg_basis_inv, diagonal_transpose, diagonal_kronecker_diagonal]
    congr 1; funext i
    rw [rootWeight, sub_eq_add_neg, zpow_add]
    rfl

abbrev Metal (n : ℕ) (E : Type) := (_a : E) × (Fin n × Fin n)
abbrev Natural (n : ℕ) (E : Type) := (_a : E) × Fin n

variable (n E)

def naturalWeight : Weights n E (Natural n E) := paste basisWeight
def metalWeight : Weights n E (Metal n E) := paste rootWeight

def standardAll [Fintype E] : Reel (naturalWeight n E) O := stack (standard O)
def ad [Fintype E] : Reel (metalWeight n E) O := stack (adOne O)

variable {n E}

lemma basis_swap (e f : E) (σ : Equiv.Perm (Fin n)) (a : E) (i j : Fin n) :
    basisWeight (Equiv.swap e f a) (σ.symm i) f j =
      basisWeight a i e (σ j) := by
  simp [basisWeight, ← Equiv.eq_symm_apply]

lemma balanced_natural : Balanced (naturalWeight n E) := by
  intro e f σ
  refine ⟨Equiv.sigmaCongr (Equiv.swap e f) (fun _ => σ.symm), ?_⟩
  rintro ⟨a,i⟩ j
  exact basis_swap e f σ a i j

lemma balanced_metal : Balanced (metalWeight n E) := by
  intro e f σ
  refine ⟨Equiv.sigmaCongr (Equiv.swap e f) (fun _ => σ.symm.prodCongr σ.symm), ?_⟩
  rintro ⟨a,i,k⟩ j
  exact congrArg₂ (· - ·) (basis_swap e f σ a i j) (basis_swap e f σ a k j)

namespace Stroke

variable (s : Stroke n E)

omit [DecidableEq E] in
lemma shaft_ne_second : s.shaft ≠ s.second := by
  intro h
  exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)

lemma metal_cross :
    ∃ i, 0 ≤ s.span (metalWeight n E) i ∧
      s.span (metalWeight n E) i < s.torque (metalWeight n E) i := by
  refine ⟨⟨s.wire,s.low,s.high⟩, ?_⟩
  cases d : s.step.down <;>
    simp [span, torque, spin, metalWeight, paste, rootWeight, basisWeight,
      low, high, d, s.shaft_ne_second, Ne.symm s.shaft_ne_second]

/-- The nonnegative atom set is exactly the coordinate units in the
parabolic Lie algebra, i.e. not mapping low to high. -/
lemma parabolic (a : E) (i j : Fin n) :
    0 ≤ s.span (metalWeight n E) ⟨a,i,j⟩ ↔
      (s.step.High a i → s.step.High a j) := by
  have h (k : Fin n) : k.val < s.step.rank ↔ k = s.shaft := by
    rw [s.rank, Fin.ext_iff]; exact Nat.lt_one_iff
  simp only [span, metalWeight, paste, rootWeight, basisWeight, Step.High,
    h, spin, wire]
  split_ifs <;> simp_all

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
