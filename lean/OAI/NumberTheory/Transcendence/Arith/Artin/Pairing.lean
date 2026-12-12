module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Quotient
public import OAI.NumberTheory.Transcendence.Shared.FilterAverage

/-!
# Character pairing of Artin representations

We extend normalized summation to the infinite compact-group setting;
the extension only needs to be meaningful on characters of these
representations. The pairing has its finite-group formula in terms of
the averaging functional; in particular it is bilinear in characters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [CharZero k]

theorem pair_eq_sum [Fintype G] :
    (A.pair B : k) = (Nat.card G : k)⁻¹ *
      ∑ g : G, B.character g * A.character g⁻¹ := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (A.ρ.card_inv_mul_sum_char_mul_char_eq_finrank B.ρ).symm


theorem pair_comm_finite [Finite G] : A.pair B = B.pair A := by
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := k)
  rw [pair_eq_sum, pair_eq_sum]
  congr 1
  exact Fintype.sum_equiv (_root_.Equiv.inv G) _ _ (fun g => by simp [mul_comm])

variable [IsTopologicalGroup G]

omit [CharZero k] in
@[simp] theorem pair_quotient (N : Subgroup G) [N.Normal]
    (ha : N ≤ A.ρ.ker) (hb : N ≤ B.ρ.ker) :
    (A.quotient N ha).pair (B.quotient N hb) = A.pair B := by
  rw [← pair_comp _ _ (QuotientGroup.mk' N) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective N), quotient_comp, quotient_comp]

variable [CompactSpace G]

theorem pair_comm : A.pair B = B.pair A := by
  let N := (A.kernel ⊓ B.kernel).toSubgroup
  erw [← A.pair_quotient B N inf_le_left inf_le_right, pair_comm_finite, pair_quotient]


open Filter

/-- Sample average over coset representatives. -/
def sampleMean (U : OpenNormalSubgroup G) : (G → k) →ₗ[k] k :=
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  (Nat.card (G ⧸ U.toSubgroup) : k)⁻¹ •
    ∑ t : G ⧸ U.toSubgroup, LinearMap.proj (t.out : G)

variable (k G) in
/-- Average functional, to apply to functions such as characters.
Use a linear extension of eventual-value; do not expect a canonical
average on arbitrary functions. -/
def average : (G → k) →ₗ[k] k :=
  have : Nonempty (OpenNormalSubgroup G) := ⟨(triv k G).kernel⟩
  (filterAverage atBot k).comp (LinearMap.pi sampleMean)

theorem pair_eq_average :
    (A.pair B : k) = average k G (fun g => B.character g * A.character g⁻¹) := by
  symm
  rw [average, LinearMap.comp_apply]
  have : Nonempty (OpenNormalSubgroup G) := ⟨A.kernel⟩
  apply filterAverage_eq
  filter_upwards [eventually_le_atBot A.kernel, eventually_le_atBot B.kernel]
    with U ha hb
  change U.toSubgroup ≤ A.ρ.ker at ha
  change U.toSubgroup ≤ B.ρ.ker at hb
  change sampleMean U _ = _
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [← A.pair_quotient B U.toSubgroup ha hb, pair_eq_sum, sampleMean,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  change B.character t.out * A.character t.out⁻¹ = _
  rw [← B.character_quotient U.toSubgroup hb, ← A.character_quotient U.toSubgroup ha,
    QuotientGroup.mk_inv, show (t.out : G ⧸ U.toSubgroup) = t from t.out_eq]


/-- `A.pairing` is the linear functional recovering multiplicities for A. -/
def pairing : (G → k) →ₗ[k] k :=
  (average k G).comp (LinearMap.mulRight k (fun g => A.character g⁻¹))

@[simp] theorem pairing_character : A.pairing B.character = A.pair B :=
  A.pair_eq_average B |>.symm

theorem pair_congr_right {B C : Artin k G} (h : B.character = C.character) :
    A.pair B = A.pair C := by
  apply Nat.cast_injective (R := k)
  rw [← pairing_character, h, pairing_character]

theorem pair_congr_left {A B : Artin k G} (C : Artin k G)
    (h : A.character = B.character) :
    A.pair C = B.pair C := by
  rw [pair_comm, pair_comm B, C.pair_congr_right h]

theorem mult_congr {A B : Artin k G} (h : A.character = B.character) :
    A.mult = B.mult :=
  funext fun _ => pair_congr_right _ h


@[simp] theorem pair_dual : A.dual.pair B.dual = A.pair B := by
  apply Nat.cast_injective (R := k)
  rw [pair_eq_average, pair_comm A, pair_eq_average]
  congr 1
  funext g
  simp [mul_comm]

theorem pair_dual_left : A.dual.pair B = A.pair B.dual := by
  rw [← pair_dual A B.dual]
  exact pair_congr_right _ (by ext; simp)

@[simp] theorem invariants_dual :
    Module.finrank k A.dual.ρ.invariants = Module.finrank k A.ρ.invariants := by
  rw [← pair_triv, ← pair_triv, ← pair_dual_left]
  exact pair_congr_left _ (by ext; simp)

theorem pair_tensor :
    (A.tensor B).pair C = A.pair (B.dual.tensor C) := by
  apply Nat.cast_injective (R := k)
  rw [pair_eq_average, pair_eq_average]
  congr 1
  funext g
  rw [character_tensor, character_tensor, Pi.mul_apply, Pi.mul_apply, character_dual]
  ac_rfl


end Artin

end OAI.NumberTheory.Transcendence
