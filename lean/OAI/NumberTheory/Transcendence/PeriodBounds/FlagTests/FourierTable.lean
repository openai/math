module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Fourier table for templates

Finite abelian groups suffice (in particular single cyclic groups as
well as vector spaces). Standard AddChar API as for MatrixApprox.DFT
and OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Characters; here normalized, group element
on the rows, arbitrary enumeration of characters on columns.
This is used both to cover local changes of coordinates and in exchanging
the two axes of a template. cf. Schanuel.GHZ.Walsh for the binary case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open Matrix
open scoped ComplexConjugate Kronecker

/-- An enumeration of all characters without repetition. -/
structure Table {X : Type} (a : AddCommGroup X) where
  χ : X ≃ AddChar X ℂ

variable {X Y : Type}

/-- Pair two additive structures. -/
abbrev prodAdd (a : AddCommGroup X) (b : AddCommGroup Y) : AddCommGroup (X × Y) :=
  inferInstance

/-- Equip any nonempty finite label set with some additive structure. -/
abbrev someAdd (X : Type) [Fintype X] [Nonempty X] : AddCommGroup X :=
  (Fintype.equivFin X).addCommGroup

/-- Positive square root, as complex number. -/
def rt (X : Type) [Fintype X] : ℂ := Real.sqrt (Fintype.card X)

variable [Fintype X] [Fintype Y]

lemma rt_sq (X : Type) [Fintype X] : rt X * rt X = Fintype.card X := by
  unfold rt
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card X))

@[simp] lemma conj_rt : conj (rt X) = rt X := by simp [rt]

@[simp] lemma rt_ne_zero [Nonempty X] : rt X ≠ 0 := by
  simp [rt]

lemma rt_prod : rt (X × Y) = rt X * rt Y := by
  rw [rt, rt, rt, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity),
    Complex.ofReal_mul]

namespace Table

/-- A choice of ordering. -/
def any (a : AddCommGroup X) : Table a where
  χ := Fintype.equivOfCardEq AddChar.card_eq.symm

/-- Check the table conditions (character variable in second place). -/
def of [AddCommGroup X] (ψ : X → X → ℂ) (zero : ∀ k, ψ 0 k = 1)
    (mul : ∀ x y k, ψ (x+y) k = ψ x k * ψ y k)
    (sep : ∀ k l, (∀ x, ψ x k = ψ x l) → k = l) :
    Table (inferInstance : AddCommGroup X) where
  χ := Equiv.ofBijective (fun k => ⟨fun x => ψ x k, zero k, fun x y => mul x y k⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨fun k l h => sep k l fun x => DFunLike.congr_fun h x, rfl⟩

variable {a : AddCommGroup X} {b : AddCommGroup Y}
variable (F : Table a) (G : Table b)

lemma sum [DecidableEq X] (x : X) :
    ∑ k, F.χ k x = if x = 0 then (Fintype.card X : ℂ) else 0 := by
  exact (F.χ.sum_comp (fun ψ => ψ x)).trans (AddChar.sum_apply_eq_ite x)

lemma pow (k x : X) : F.χ k x ^ Fintype.card X = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- Fourier matrix. -/
def wing : Matrix X X ℂ :=
  Matrix.of fun x k => F.χ k x / rt X

lemma wing_apply (x k : X) : F.wing x k = F.χ k x / rt X := rfl

lemma conj_wing (x k : X) : conj (F.wing x k) = F.wing (-x) k := by
  rw [wing_apply, map_div₀, conj_rt, ← AddChar.map_neg_eq_conj, wing_apply]

@[simp]
lemma mul_conjTranspose [DecidableEq X] : F.wing * F.wingᴴ = 1 := by
  ext x y
  rw [mul_apply, one_apply]
  simp_rw [conjTranspose_apply, ← starRingEnd_apply, F.conj_wing,
    wing_apply, div_mul_div_comm, ← AddChar.map_add_eq_mul]
  rw [← Finset.sum_div, F.sum, rt_sq, ← sub_eq_add_neg]
  simp only [sub_eq_zero]
  split <;> simp

@[simp]
lemma conjTranspose_mul [DecidableEq X] : F.wingᴴ * F.wing = 1 :=
  mul_eq_one_comm.mp F.mul_conjTranspose

lemma v_wing (v : AbsoluteValue ℂ ℝ) (h : v (Fintype.card X) = 1) (x k : X) :
    v (F.wing x k) = 1 := by
  have s : v (rt X) = 1 := by
    rw [← rt_sq, map_mul] at h
    nlinarith [v.nonneg (rt X)]
  rw [F.wing_apply, map_div₀, s, div_one]
  apply (pow_left_strictMonoOn₀ (Fintype.card_ne_zero : Fintype.card X ≠ 0)).injOn
    (v.nonneg _) zero_le_one
  dsimp
  rw [← map_pow, F.pow, map_one, one_pow]

/-- Pair tables. -/
def prod : Table (prodAdd a b) :=
  of (fun x k => F.χ k.1 x.1 * G.χ k.2 x.2) (by simp)
    (by simp [AddChar.map_add_eq_mul, mul_mul_mul_comm])
    (fun k l h => Prod.ext
      (F.χ.injective <| DFunLike.ext _ _ fun x => by simpa using h (x,0))
      (G.χ.injective <| DFunLike.ext _ _ fun y => by simpa using h (0,y)))

lemma prod_χ (k x : X × Y) :
    (F.prod G).χ k x = F.χ k.1 x.1 * G.χ k.2 x.2 := rfl

@[simp]
lemma wing_prod : (F.prod G).wing = F.wing ⊗ₖ G.wing := by
  ext x k
  rw [kroneckerMap_apply, wing_apply, prod_χ, rt_prod, wing_apply, wing_apply, div_mul_div_comm]

lemma separates {x y : X} (h : ∀ k, F.χ k x = F.χ k y) : x = y := by
  rw [← sub_eq_zero, ← AddChar.forall_apply_eq_zero]
  intro ψ; obtain ⟨k,rfl⟩ := F.χ.surjective ψ
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, h, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

/-- The frequency group. Generally differs from the original additive structure! -/
abbrev freq : AddCommGroup X := F.χ.addCommGroup

/-- Inverse Fourier table. -/
def dual : Table F.freq :=
  @of X _ F.freq (fun x k => conj (F.χ x k))
    (fun k => by
      change conj (F.χ (F.χ.symm 0) k) = _
      rw [Equiv.apply_symm_apply, AddChar.zero_apply, map_one])
    (fun x y k => by
      change conj (F.χ (F.χ.symm (F.χ x + F.χ y)) k) = _
      rw [Equiv.apply_symm_apply, AddChar.add_apply, map_mul])
    (fun _ _ h => F.separates fun k => (starRingEnd ℂ).injective (h k))

lemma dual_χ (k x : X) : F.dual.χ k x = conj (F.χ x k) := rfl

@[simp] lemma wing_dual : F.dual.wing = F.wingᴴ := by
  ext
  rw [wing_apply, dual_χ, conjTranspose_apply, wing_apply, ← starRingEnd_apply, map_div₀,
    conj_rt]

/-- Applying Fourier to a four-fold equal-label tensor, with minus
signs on the taps, gives a rational tensor. This will let us
restrict all tests in the arithmetic comparison to rational inputs. -/
lemma triple [DecidableEq X] (x y z w : X) :
    ∑ k, F.wing x k * (conj (F.wing y k) * conj (F.wing z k) * conj (F.wing w k)) =
      if x = y+z+w then (Fintype.card X : ℂ)⁻¹ else 0 := by
  simp_rw [conj_wing, wing_apply, div_mul_div_comm, ← AddChar.map_add_eq_mul]
  rw [← Finset.sum_div, F.sum,
    show rt X * (rt X * rt X * rt X) = (Fintype.card X : ℂ) ^ 2 by rw [← rt_sq]; ring,
    show x + (-y + -z + -w) = x - (y+z+w) by abel]
  simp only [sub_eq_zero]
  split
  · field_simp
  · rw [zero_div]

end Table
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
