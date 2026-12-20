module

public import OAI.RingTheory.AdditiveSubstitution.FormalSeries
public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
import OAI.Analysis.Nonarchimedean.Ultrametric.Basic

/-!
# Additive substitutions with good reduction

For an additive substitution with integral coefficients and unit leading and linear
coefficients, both the twisted substitution and its distinguished coordinate are bounded.
The roots of the cover are integral and distinct roots have distance one.
The preimages of the polynomial and Tate subrings are compatible with
composition and extension of the coefficient field.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution

open OAI.Analysis.Nonarchimedean BoundedSeries

/-- A substitution with integral coefficients and unit linear and leading coefficients. -/
@[ext]
structure Integral (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    extends AdditiveSubstitution p K where
  integral : ‖ofPolynomial cover‖ ≤ 1
  linear_unit : ‖cover.coeff 1‖ = 1
  leading_unit : ‖cover.leadingCoeff‖ = 1

namespace Integral

variable {p : ℕ} {K L : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L]
    (A B : Integral p K)

theorem norm_coeff_le_one (i : ℕ) : ‖A.cover.coeff i‖ ≤ 1 :=
  coeff_ofPolynomial i A.cover ▸ (norm_coeff_le ..).trans A.integral

section Roots

open Polynomial

/-- A nonzero root has norm one. Away from the unit sphere either the
linear term or the leading term strictly dominates the remaining terms. -/
theorem norm_root [NeZero p] {x : K} (hx : A.cover.eval x = 0) (hx0 : x ≠ 0) :
    ‖x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx0
  have absurd (i : ℕ) (h : ‖A.cover.coeff i‖ = 1)
      (hl : ∀ j, A.cover.coeff j ≠ 0 → j ≠ i → ‖x‖ ^ j < ‖x‖ ^ i) : False := by
    have hi : A.cover.coeff i ≠ 0 := norm_pos_iff.mp (h ▸ zero_lt_one)
    rw [eval_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr hi)] at hx
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hx)
    rw [norm_mul, h, norm_pow, one_mul, norm_neg] at hnorm
    apply hnorm.not_gt
    refine Ultrametric.sum_lt (pow_pos hp _) fun j hj => ?_
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (A.norm_coeff_le_one j)).trans_lt
      (hl _ (mem_support_iff.mp hj) hne)
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · refine (absurd 1 A.linear_unit fun j hj hne => pow_lt_pow_right_of_lt_one₀ hp h
      (lt_of_le_of_ne ?_ hne.symm)).elim
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hj A.isAdditive.coeff_zero)
  · exact h
  · exact (absurd _ A.leading_unit fun j hj hne => pow_lt_pow_right₀ h
      ((le_natDegree_of_ne_zero hj).lt_of_ne hne)).elim

theorem norm_root_le [NeZero p] {x : K} (hx : A.cover.eval x = 0) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  exact (norm_root A hx h).le

theorem separable [CharP K p] : A.cover.Separable :=
  ⟨0, Polynomial.C (A.cover.coeff 1)⁻¹, by
    rw [A.isAdditive.derivative, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ A.linear_ne_zero, C_1]⟩

variable [Fact p.Prime] [CharP K p]

/-- Distinct roots remain distinct in the residue field. -/
theorem root_gap {x y : K} (hx : A.cover.eval x = 0) (hy : A.cover.eval y = 0)
    (hne : x ≠ y) : ‖x - y‖ = 1 :=
  norm_root A (by rw [A.isAdditive.eval_sub, hx, hy, sub_zero]) (sub_ne_zero.mpr hne)

end Roots

def id (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] : Integral p K where
  toAdditiveSubstitution := AdditiveSubstitution.id p K
  integral := by simpa only [AdditiveSubstitution.cover_id, ofPolynomial_X] using (norm_X_le (R := K))
  linear_unit := by simp
  leading_unit := by simp

theorem toAdditiveSubstitution_id : (id p K).toAdditiveSubstitution = AdditiveSubstitution.id p K := rfl
@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = Polynomial.X := rfl

def map (φ : K →+*₁ L) : Integral p L where
  toAdditiveSubstitution := A.toAdditiveSubstitution.map φ.toRingHom
  integral := by
    rw [AdditiveSubstitution.cover_map, ← map_ofPolynomial]
    exact ((BoundedSeries.map φ).norm_le _).trans A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.coeff_map]
    exact (φ.norm_map _).trans A.linear_unit
  leading_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.leadingCoeff_map_of_injective (RingHom.injective _)]
    exact (φ.norm_map _).trans A.leading_unit

theorem toAdditiveSubstitution_map (φ : K →+*₁ L) :
    (A.map φ).toAdditiveSubstitution = A.toAdditiveSubstitution.map φ.toRingHom := rfl
@[simp] theorem twist_map (φ : K →+*₁ L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ : K →+*₁ L) : (A.map φ).cover = A.cover.map φ.toRingHom := rfl

def coordinate : BoundedSeries K :=
  reparam (X ^ p ^ A.twist) (compInverse (ofPolynomial A.cover))

@[simp] theorem constantCoeff_coordinate : constantCoeff A.coordinate = 0 := by simp [coordinate]

theorem norm_coordinate_le : ‖A.coordinate‖ ≤ 1 :=
  ((reparam _).norm_le _).trans (norm_compInverse_le _)

variable [Fact p.Prime]

theorem constantCoeff_cover : constantCoeff (ofPolynomial A.cover) = 0 :=
  A.toAdditiveSubstitution.constantCoeff_cover

theorem isReversible : IsReversible (ofPolynomial A.cover) :=
  isReversible_of_norm A.constantCoeff_cover A.integral (by rw [coeff_ofPolynomial, A.linear_unit])

@[simp] theorem toPowerSeries_coordinate : toPowerSeries A.coordinate =
    A.toAdditiveSubstitution.coordinate := by
  rw [coordinate, toPowerSeries_reparam_X_pow A.q_ne_zero, toPowerSeries_compInverse A.isReversible,
    toPowerSeries_ofPolynomial, ← PowerSeries.reparam_X_pow, AdditiveSubstitution.coordinate]

variable [CharP K p]

def twistedMap : BoundedSeries K →+* BoundedSeries K :=
  (reparam (ofPolynomial A.cover)).toRingHom.comp (mapFrobenius p A.twist)

theorem twistedMap_apply (f : BoundedSeries K) :
    A.twistedMap f = reparam (ofPolynomial A.cover) (mapFrobenius p A.twist f) := rfl

@[simp] theorem toPowerSeries_twistedMap (f : BoundedSeries K) :
    toPowerSeries (A.twistedMap f) = A.toAdditiveSubstitution.twistedMap (toPowerSeries f) := by
  rw [twistedMap_apply, toPowerSeries_reparam A.constantCoeff_cover A.integral,
    toPowerSeries_mapFrobenius, toPowerSeries_ofPolynomial, AdditiveSubstitution.twistedMap_apply]

theorem twistedMap_injective : Function.Injective A.twistedMap :=
  (reparam_compInverse_leftInverse A.isReversible).injective.comp (mapFrobenius_injective p A.twist)

@[simp] theorem norm_twistedMap (f : BoundedSeries K) : ‖A.twistedMap f‖ = ‖f‖ ^ p ^ A.twist := by
  rw [twistedMap_apply, norm_reparam A.isReversible, norm_mapFrobenius]

theorem norm_twistedMap_le_one {f : BoundedSeries K} (h : ‖f‖ ≤ 1) : ‖A.twistedMap f‖ ≤ 1 := by
  rw [norm_twistedMap]; exact pow_le_one₀ (norm_nonneg _) h

theorem continuous_twistedMap : Continuous A.twistedMap :=
  (reparam _).continuous.comp (continuous_mapFrobenius p A.twist)

@[simp] theorem twistedMap_C (a : K) : A.twistedMap (C a) = C (a ^ p ^ A.twist) := by
  rw [twistedMap_apply, mapFrobenius_C, reparam_C]

@[simp] theorem twistedMap_X : A.twistedMap X = ofPolynomial A.cover := by
  rw [twistedMap_apply, mapFrobenius_X, reparam_X A.constantCoeff_cover A.integral]

theorem twistedMap_X_eval₂ : A.twistedMap X = A.cover.eval₂ C.toRingHom X := by
  rw [twistedMap_X]
  exact ofPolynomial_eq_aeval A.cover

@[simp] theorem constantCoeff_twistedMap (f : BoundedSeries K) :
    constantCoeff (A.twistedMap f) = constantCoeff f ^ p ^ A.twist := by
  rw [twistedMap_apply, constantCoeff_reparam, constantCoeff_mapFrobenius]

@[simp] theorem twistedMap_coordinate : A.twistedMap A.coordinate = X ^ p ^ A.twist :=
  toPowerSeries_injective (by simp)

@[simp] theorem twistedMap_reparam_coordinate (f : BoundedSeries K) :
    A.twistedMap (reparam A.coordinate f) = f ^ p ^ A.twist := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
    toPowerSeries_coordinate, AdditiveSubstitution.twistedMap_reparam_coordinate, map_pow]

@[simp] theorem norm_reparam_coordinate (f : BoundedSeries K) : ‖reparam A.coordinate f‖ = ‖f‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) A.q_ne_zero).mp
  rw [← A.norm_twistedMap, twistedMap_reparam_coordinate, norm_pow]

theorem isometry_reparam_coordinate : Isometry (reparam A.coordinate) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr A.norm_reparam_coordinate

theorem reparam_coordinate_cover : reparam A.coordinate (ofPolynomial A.cover) = X ^ p ^ A.twist := by
  apply A.twistedMap_injective
  rw [twistedMap_reparam_coordinate, map_pow, twistedMap_X]

theorem eval₂_coordinate_cover : A.cover.eval₂ C.toRingHom A.coordinate = X ^ p ^ A.twist :=
  (reparam_ofPolynomial A.constantCoeff_coordinate A.norm_coordinate_le A.cover).symm.trans
    A.reparam_coordinate_cover

theorem coordinate_p_induction (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hy : A.coordinate ^ p ∈ T) : A.coordinate ∈ T :=
  A.toAdditiveSubstitution.mem_of_eval₂_pow_mem T C.toRingHom
    (fun _ => hC _ (A.norm_coeff_le_one _))
    (hC _ (by rw [norm_inv, A.linear_unit, inv_one]))
    (by rw [eval₂_coordinate_cover]; exact T.pow_mem hX _)
    1 (by rwa [pow_one])

@[simp] theorem twistedMap_id (f : BoundedSeries K) : (id p K).twistedMap f = f :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

@[simp] theorem coordinate_id : (id p K).coordinate = X :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

theorem twistedMap_ofPolynomial (f : Polynomial K) :
    A.twistedMap (ofPolynomial f) = ofPolynomial ((f.map (iterateFrobenius K p A.twist)).comp A.cover) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_ofPolynomial, toPowerSeries_ofPolynomial,
    AdditiveSubstitution.twistedMap_coe]

theorem map_twistedMap [CharP L p] (φ : K →+*₁ L) (f : BoundedSeries K) :
    BoundedSeries.map φ (A.twistedMap f) = (A.map φ).twistedMap (BoundedSeries.map φ f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_map, toPowerSeries_twistedMap, AdditiveSubstitution.map_twistedMap,
    toAdditiveSubstitution_map]

theorem map_coordinate [CharP L p] (φ : K →+*₁ L) :
    BoundedSeries.map φ A.coordinate = (A.map φ).coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_map, toPowerSeries_coordinate, AdditiveSubstitution.map_coordinate,
    toPowerSeries_coordinate, toAdditiveSubstitution_map]

/-- Composition of substitutions with good reduction. -/
def trans : Integral p K where
  toAdditiveSubstitution := A.toAdditiveSubstitution.trans B.toAdditiveSubstitution
  integral := by
    rw [AdditiveSubstitution.cover_trans, ← B.twistedMap_ofPolynomial]
    exact B.norm_twistedMap_le_one A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_trans, (A.isAdditive.map _).coeff_one_comp, Polynomial.coeff_map,
        iterateFrobenius_def, norm_mul, norm_pow, A.linear_unit, B.linear_unit, one_pow, one_mul]
  leading_unit := by
    rw [AdditiveSubstitution.cover_trans, Polynomial.leadingCoeff_comp B.natDegree_cover_pos.ne',
        Polynomial.leadingCoeff_map_of_injective (RingHom.injective _),
        iterateFrobenius_def, norm_mul, norm_pow, norm_pow, A.leading_unit, B.leading_unit,
        one_pow, one_pow, one_mul]

theorem toAdditiveSubstitution_trans : (A.trans B).toAdditiveSubstitution =
    A.toAdditiveSubstitution.trans B.toAdditiveSubstitution := rfl

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem ofPolynomial_cover_trans : ofPolynomial (A.trans B).cover = B.twistedMap (ofPolynomial A.cover) :=
  (B.twistedMap_ofPolynomial _).symm

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree :=
  A.toAdditiveSubstitution.natDegree_cover_trans _

omit [Fact p.Prime] [CharP K p] in
theorem toAdditiveSubstitution_injective : Function.Injective (toAdditiveSubstitution (p := p) (K := K)) :=
  fun _ _ h => Integral.ext (congrArg AdditiveSubstitution.twist h)
    (congrArg AdditiveSubstitution.cover h)

@[simp] theorem trans_id : A.trans (id p K) = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.trans_id

@[simp] theorem id_trans : (id p K).trans A = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.id_trans

theorem trans_assoc (C : Integral p K) : (A.trans B).trans C = A.trans (B.trans C) :=
  toAdditiveSubstitution_injective (A.toAdditiveSubstitution.trans_assoc ..)

theorem twistedMap_trans (f : BoundedSeries K) :
    (A.trans B).twistedMap f = B.twistedMap (A.twistedMap f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_twistedMap, toAdditiveSubstitution_trans, AdditiveSubstitution.twistedMap_trans]

theorem coordinate_trans : (A.trans B).coordinate = reparam A.coordinate B.coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_coordinate, toAdditiveSubstitution_trans, AdditiveSubstitution.coordinate_trans,
      toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
        toPowerSeries_coordinate, toPowerSeries_coordinate]

theorem map_trans [CharP L p] (φ : K →+*₁ L) :
    (A.trans B).map φ = (A.map φ).trans (B.map φ) := by
  refine Integral.ext rfl ?_
  apply ofPolynomial_injective
  rw [cover_map, ← map_ofPolynomial, ofPolynomial_cover_trans, ofPolynomial_cover_trans,
    map_twistedMap, map_ofPolynomial, cover_map]

/-! ### Preimages of the polynomial and Tate subrings -/

/-- Bounded series whose twisted substitution is a polynomial. -/
def polynomialSubring : Subring (BoundedSeries K) := BoundedSeries.polynomialSubring.comap A.twistedMap

theorem mem_polynomialSubring_iff (f : BoundedSeries K) :
    f ∈ A.polynomialSubring ↔ IsPolynomial (A.twistedMap f) := .rfl

theorem C_mem_polynomialSubring (a : K) : C a ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_C]; exact isPolynomial_C _

theorem X_mem_polynomialSubring : X ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_X]; exact isPolynomial_ofPolynomial _

theorem coordinate_mem_polynomialSubring : A.coordinate ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_coordinate]; exact isPolynomial_X.pow _

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : f ∈ A.polynomialSubring :=
  BoundedSeries.polynomialSubring_le A.C_mem_polynomialSubring A.X_mem_polynomialSubring hf

@[simp] theorem polynomialSubring_id : (id p K).polynomialSubring = BoundedSeries.polynomialSubring := by
  ext f; rw [mem_polynomialSubring_iff, twistedMap_id]; rfl

theorem polynomialSubring_le_trans : A.polynomialSubring ≤ (A.trans B).polynomialSubring := by
  intro f hf
  rw [mem_polynomialSubring_iff, twistedMap_trans, ← mem_polynomialSubring_iff]
  exact B.mem_polynomialSubring ((A.mem_polynomialSubring_iff _).mp hf)

theorem reparam_coordinate_mem_polynomialSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).polynomialSubring ↔ f ∈ B.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius, isPolynomial_reparam_X_pow A.q_ne_zero,
    isPolynomial_mapFrobenius_iff, mem_polynomialSubring_iff]

theorem reparam_coordinate_mem_polynomialSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.polynomialSubring ↔ IsPolynomial f := by
  simpa only [trans_id, polynomialSubring_id, BoundedSeries.mem_polynomialSubring] using
    A.reparam_coordinate_mem_polynomialSubring_trans_iff (id p K) f

theorem map_mem_polynomialSubring_iff [CharP L p] (φ : K →+*₁ L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, mem_polynomialSubring_iff, ← map_twistedMap,
    isPolynomial_map_iff φ.isometry.injective]

/-- Bounded series whose twisted substitution converges on the closed unit disk. -/
def tateSubring : Subring (BoundedSeries K) := BoundedSeries.tateSubring.comap A.twistedMap

theorem mem_tateSubring_iff (f : BoundedSeries K) : f ∈ A.tateSubring ↔ IsTate (A.twistedMap f) := .rfl

theorem C_mem_tateSubring (a : K) : C a ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_C]; exact isTate_C _

theorem X_mem_tateSubring : X ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_X]; exact isTate_ofPolynomial _

theorem coordinate_mem_tateSubring : A.coordinate ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_coordinate]; exact isTate_X.pow _

theorem polynomialSubring_le_tateSubring : A.polynomialSubring ≤ A.tateSubring :=
  fun _ h => BoundedSeries.polynomialSubring_le_tateSubring h

theorem isClosed_tateSubring : IsClosed (A.tateSubring : Set (BoundedSeries K)) :=
  BoundedSeries.isClosed_tateSubring.preimage A.continuous_twistedMap

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : f ∈ A.tateSubring :=
  BoundedSeries.tateSubring_le A.isClosed_tateSubring A.C_mem_tateSubring A.X_mem_tateSubring hf

@[simp] theorem tateSubring_id : (id p K).tateSubring = BoundedSeries.tateSubring := by
  ext f; rw [mem_tateSubring_iff, twistedMap_id]; rfl

theorem tateSubring_le_trans : A.tateSubring ≤ (A.trans B).tateSubring := by
  intro f hf
  rw [mem_tateSubring_iff, twistedMap_trans, ← mem_tateSubring_iff]
  exact B.mem_tateSubring ((A.mem_tateSubring_iff _).mp hf)

theorem reparam_coordinate_mem_tateSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).tateSubring ↔ f ∈ B.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius,
      isTate_reparam_X_pow A.q_ne_zero, isTate_mapFrobenius_iff, mem_tateSubring_iff]

theorem reparam_coordinate_mem_tateSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.tateSubring ↔ IsTate f := by
  simpa only [trans_id, tateSubring_id, BoundedSeries.mem_tateSubring] using
    A.reparam_coordinate_mem_tateSubring_trans_iff (id p K) f

theorem map_mem_tateSubring_iff [CharP L p] (φ : K →+*₁ L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).tateSubring ↔ f ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, mem_tateSubring_iff, ← map_twistedMap, isTate_map_iff φ.isometry]

/-- A formal substitution polynomial has a bounded lift. We may choose the
lift in any subring containing X, y and constants. -/
theorem formal_polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.toAdditiveSubstitution.polynomialSubring ≤ S.map toPowerSeries :=
  A.toAdditiveSubstitution.polynomialSubring_le (fun a => ⟨_, hC a, toPowerSeries_C a⟩)
    ⟨_, hX, toPowerSeries_X⟩ ⟨_, hy, A.toPowerSeries_coordinate⟩

theorem toPowerSeries_mem_polynomialSubring_iff (f : BoundedSeries K) :
    toPowerSeries f ∈ A.toAdditiveSubstitution.polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [AdditiveSubstitution.mem_polynomialSubring_iff, ← toPowerSeries_twistedMap,
    isPolynomial_toPowerSeries, mem_polynomialSubring_iff]

theorem polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.polynomialSubring ≤ S := by
  intro f hf
  obtain ⟨g,hg,h⟩ := A.formal_polynomialSubring_le hC hX hy ((A.toPowerSeries_mem_polynomialSubring_iff _).mpr hf)
  exact toPowerSeries_injective h ▸ hg

end Integral

end OAI.RingTheory.AdditiveSubstitution
