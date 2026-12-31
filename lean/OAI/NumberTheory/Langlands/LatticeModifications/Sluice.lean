module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# A polynomial family of invertible matrices

Uniformly surjects modulo right diagonal scalings, over all local rings.
Gaussian elimination with each pivot obtained by adding a combination of
the other rows (and then clearing by subtracting multiples of that row).
Both row operations have fixed polynomial parametrizations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sluice

open Matrix

variable {m : Type} [Fintype m] [DecidableEq m]
  {R S : Type} [CommRing R] [CommRing S]

/-- Pivot row coefficient vector (forget the pivot entry). -/
def erase (i : m) (v : m → R) : m → R := v - Pi.single i (v i)

def shear (v w : m → R) (h : w ⬝ᵥ v = 0) : GL m R where
  val := 1 + vecMulVec v w
  inv := 1 - vecMulVec v w
  val_inv := by simp [mul_sub, add_mul, vecMulVec_mul_vecMulVec, h]
  inv_val := by simp [sub_mul, mul_add, vecMulVec_mul_vecMulVec, h]

lemma shear_mul (v w : m → R) (h) (M : GL m R) (k j : m) :
    (shear v w h * M).val k j = M.val k j + v k * (w ᵥ* M.val) j := by
  change ((1 + _) * M.val) k j = _
  rw [add_mul, one_mul, vecMulVec_mul]
  rfl

def lift (i : m) (v : m → R) : GL m R :=
  shear (Pi.single i 1) (erase i v) (by simp [erase])

def clear (i : m) (v : m → R) : GL m R :=
  shear (erase i v) (Pi.single i 1) (by simp [erase])

lemma clear_mul (i : m) (v : m → R) (M : GL m R) (k j : m) :
    (clear i v * M).val k j = M.val k j + erase i v k * M.val i j := by
  rw [clear, shear_mul]
  simp [Matrix.vecMul]
lemma map_clear (f : R →+* S) (i : m) (v : m → R) :
    GeneralLinearGroup.map f (clear i v) = clear i (f ∘ v) := by
  apply Units.ext
  ext k j
  change f ((1 + _ : Matrix m m R) k j) = (1 + _ : Matrix m m S) k j
  simp [vecMulVec_apply, one_apply, erase, Pi.single_apply, apply_ite f]

lemma map_lift (f : R →+* S) (i : m) (v : m → R) :
    GeneralLinearGroup.map f (lift i v) = lift i (f ∘ v) := by
  apply Units.ext
  ext k j
  change f ((1 + _ : Matrix m m R) k j) = (1 + _ : Matrix m m S) k j
  simp [vecMulVec_apply, one_apply, erase, Pi.single_apply, apply_ite f]

def Done (s : Finset m) (M : GL m R) : Prop :=
  ∀ j ∈ s, ∀ k, k ≠ j → M.val k j = 0

lemma uplift (i : m) (M : GL m R) (k j : m) :
    (lift i (M.inv i) * M).val k j = M.val k j + (Pi.single i 1 : m → R) k *
      ((1 : Matrix m m R) i j - M.inv i i * M.val i j) := by
  rw [lift, shear_mul, erase, sub_vecMul, Pi.sub_apply]
  have hv : (M.inv i ᵥ* M.val) j = (1 : Matrix m m R) i j :=
    congrArg (fun x : Matrix m m R => x i j) M.inv_val
  rw [hv]
  simp [Matrix.vecMul]

lemma make_pivot [IsLocalRing R] {s : Finset m} {i : m} (hi : i ∉ s)
    {M : GL m R} (hM : Done s M) :
    ∃ v : m → R, Done s (lift i v * M) ∧ IsUnit ((lift i v * M).val i i) := by
  by_cases hu : IsUnit (M.val i i)
  · refine ⟨0, ?_⟩
    have ho : lift i (0 : m → R) = 1 := by
      apply Units.ext
      change 1 + vecMulVec _ _ = 1
      simp [erase]
    rw [ho, one_mul]
    exact ⟨hM, hu⟩
  refine ⟨M.inv i, ?_, ?_⟩
  · intro j hj k hk
    have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [uplift]
    simp [hM j hj k hk, hM j hj i hij, one_apply, hij]
  rw [uplift, Pi.single_eq_same, one_mul, one_apply_eq]
  let y := M.inv i i
  let x := M.val i i
  apply Or.resolve_right (b := IsUnit ((y-1)*x))
  · apply IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    change IsUnit (x + (1 - y*x) + (y-1)*x)
    rw [sub_mul, one_mul]
    convert isUnit_one (M := R) using 1
    abel
  · exact fun h => hu (isUnit_of_mul_isUnit_right h)


lemma complete_pivot {s : Finset m} {i : m} (hi : i ∉ s)
    {M : GL m R} (hM : Done s M) (hu : IsUnit (M.val i i)) :
    ∃ w : m → R, Done (insert i s) (clear i w * M) := by
  refine ⟨fun k => -M.val k i * hu.unit⁻¹, ?_⟩
  intro j hj k hk
  rw [clear_mul]
  rcases Finset.mem_insert.mp hj with rfl | hj
  · have hui : (↑hu.unit⁻¹ : R) * M.val j j = 1 := hu.unit.inv_val
    simp [erase, hk, mul_assoc, hui]
  · have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [hM j hj k hk, hM j hj i hij, mul_zero, add_zero]
structure Paddle (s : Finset m) where
  I : Type
  fin : Finite I
  poly {R : Type} [CommRing R] : (I → R) → GL m R
  natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x) :
    GeneralLinearGroup.map f (poly x) = poly (f ∘ x)
  full {R : Type} [CommRing R] [IsLocalRing R] (M : GL m R) :
    ∃ x, Done s (poly x * M)

attribute [instance] Paddle.fin

lemma has_paddle (s : Finset m) : Nonempty (Paddle s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{
      I := Empty
      fin := inferInstance
      poly _ := 1
      natural _ _ := map_one _
      full _ := ⟨0, fun j hj => (Finset.notMem_empty j hj).elim⟩ }⟩
  | @insert i s hi ih =>
    obtain ⟨p⟩ := ih
    refine ⟨{
      I := (m ⊕ m) ⊕ p.I
      fin := inferInstance
      poly x := clear i (x ∘ Sum.inl ∘ Sum.inl) * lift i (x ∘ Sum.inl ∘ Sum.inr) * p.poly (x ∘ Sum.inr)
      natural := ?_
      full := ?_ }⟩
    · intro R S _ _ f x
      rw [map_mul, map_mul, map_clear, map_lift, p.natural]
      rfl
    · intro R _ _ M
      obtain ⟨x, hx⟩ := p.full M
      obtain ⟨v, hv, hu⟩ := make_pivot hi hx
      obtain ⟨w, hw⟩ := complete_pivot hi hv hu
      refine ⟨Sum.elim (Sum.elim w v) x, ?_⟩
      rw [mul_assoc, mul_assoc]
      exact hw
