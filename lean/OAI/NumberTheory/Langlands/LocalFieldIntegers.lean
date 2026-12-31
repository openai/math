module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-!
# Rings of integers

`integers K` for ultrametric normed fields. The carrier is
definitionally `{ x | ‖x‖ ≤ 1 }`. An extension of such fields is
represented by `[Algebra K L] [NormSMulClass K L]`, and induces
an extension of rings of integers via instance inference.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace OAI.NumberTheory.Langlands

section NormedField

variable (K : Type) [NormedField K] [IsUltrametricDist K]

/-- The ring of integers in an ultrametric normed field. -/
def integers : ValuationSubring K :=
  NormedField.valuation.valuationSubring

/-- The residue field of an ultrametric normed field. -/
abbrev resField := ResidueField (integers K)

/-- Size of the residue field (or zero if infinite). -/
def resCard : ℕ := Nat.card (resField K)

variable {K}

theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem integers.norm_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop

theorem integers.mem_maximalIdeal {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖(x : K)‖ < 1 :=
  Valuation.mem_maximalIdeal_iff K NormedField.valuation

theorem integers.isUnit_iff {x : integers K} : IsUnit x ↔ ‖(x : K)‖ = 1 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal, not_lt]
  exact (norm_le_one x).ge_iff_eq

namespace integers

variable (K)

theorem coe_eq : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext x
  simp [mem_integers, Metric.mem_closedBall]

theorem isOpen : IsOpen (integers K : Set K) :=
  coe_eq K ▸ IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

theorem isClosed : IsClosed (integers K : Set K) :=
  coe_eq K ▸ Metric.isClosed_closedBall

instance [CompleteSpace K] : CompleteSpace (integers K) :=
  (isClosed K).completeSpace_coe

variable (L : Type) [NormedField L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

instance : Algebra (integers K) (integers L) where
  smul x y := ⟨(x : K) • (y : L), by
    rw [mem_integers, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) x.prop).trans y.prop⟩
  algebraMap := {
    toFun x := ⟨algebraMap K L x, by rw [mem_integers, norm_algebraMap'']; exact x.prop⟩
    map_one' := Subtype.ext (map_one (algebraMap K L))
    map_zero' := Subtype.ext (map_zero (algebraMap K L))
    map_mul' x y := Subtype.ext (map_mul (algebraMap K L) (x : K) (y : K))
    map_add' x y := Subtype.ext (map_add (algebraMap K L) (x : K) (y : K)) }
  commutes' _ _ := mul_comm _ _
  smul_def' x y := Subtype.ext (Algebra.smul_def (x : K) (y : L))

variable {K}

@[simp]
theorem coe_algebraMap (x : integers K) :
    ((algebraMap (integers K) (integers L) x : integers L) : L) = algebraMap K L x :=
  rfl

instance : IsLocalHom (algebraMap (integers K) (integers L)) where
  map_nonunit x := by rw [isUnit_iff, isUnit_iff, coe_algebraMap, norm_algebraMap'']; exact id

instance : FaithfulSMul (integers K) (integers L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

instance : IsScalarTower (integers K) (integers L) L :=
  .of_algebraMap_eq fun _ ↦ rfl

instance {M : Type} [NormedField M] [IsUltrametricDist M]
    [Algebra L M] [Algebra K M] [NormSMulClass K M] [NormSMulClass L M]
    [IsScalarTower K L M] :
    IsScalarTower (integers K) (integers L) (integers M) :=
  .of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L M x)

end integers

end NormedField

namespace integers

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem isCompact : IsCompact (integers K : Set K) :=
  coe_eq K ▸ isCompact_closedBall 0 1

instance : CompactSpace (integers K) := isCompact_iff_compactSpace.mp (isCompact K)

private theorem dvr :
    IsDiscreteValuationRing (integers K) ∧ Finite (resField K) := by
  let : Valued K NNReal := NormedField.toValued
  let : (Valued.v (R := K)).RankOne :=
    inferInstanceAs (NormedField.valuation (K := K)).RankOne
  apply And.right
  exact Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
    (inferInstance : CompactSpace (integers K))

instance : IsDiscreteValuationRing (integers K) := (dvr K).1

instance : Finite (ResidueField (integers K)) := (dvr K).2

end integers

theorem one_lt_resCard (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : 1 < resCard K :=
  Finite.one_lt_card

section

variable (K : Type) [NormedField K] [IsUltrametricDist K]

theorem not_isArch : ¬ IsArch K := by
  intro h
  have := IsUltrametricDist.norm_natCast_le_one K 2
  rw [h.norm_nat] at this
  norm_num at this

theorem ringChar_resField_dvd (n : ℕ) :
    ringChar (resField K) ∣ n ↔ ‖(n : K)‖ < 1 := by
  rw [← ringChar.spec, ← map_natCast (residue (integers K)),
    residue_eq_zero_iff, integers.mem_maximalIdeal]
  simp

end

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem resChar_spec :
    (ringChar (resField K)).Prime ∧
      ‖(ringChar (resField K) : K)‖ = (ringChar (resField K) : ℝ)⁻¹ := by
  obtain ⟨-, p, hp⟩ := (LocalFld.normalized (K := K)).resolve_left (not_isArch K)
  have he : ringChar (resField K) = p.val := by
    apply CharP.ringChar_of_prime_eq_zero p.prop
    rw [ringChar.spec, ringChar_resField_dvd, hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  rw [he]
  exact ⟨p.prop, hp⟩

/-- Prime residue characteristic. -/
def resChar : Nat.Primes := ⟨ringChar (resField K), (resChar_spec K).1⟩

theorem ringChar_resField : ringChar (resField K) = (resChar K).val := rfl

instance : CharP (resField K) (resChar K).val := ringChar.charP _

theorem norm_resChar :
    ‖((resChar K).val : K)‖ = ((resChar K).val : ℝ)⁻¹ :=
  (resChar_spec K).2

theorem resChar_eq_iff (p : Nat.Primes) :
    resChar K = p ↔ ‖(p.val : K)‖ < 1 := by
  rw [← ringChar_resField_dvd, ringChar_resField, ← Nat.Primes.coe_nat_inj]
  exact (Nat.prime_dvd_prime_iff_eq (resChar K).prop p.prop).symm

end

end OAI.NumberTheory.Langlands
