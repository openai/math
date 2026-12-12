module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Detecting the integer polynomial ring by nonarchimedean places

We use Gauss absolute-value extension for the multiplicity absolute
values at primes in a UFD.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open IntermediateField MvPolynomial UniqueFactorizationMonoid

-- Turn the prime multiplicity into an absolute value.
def cost : ℕ∞ → ℝ
  | (n : ℕ) => (2:ℝ)⁻¹ ^ n
  | ⊤ => 0

lemma cost_strict : StrictAnti cost := by
  intro m n h
  cases m with
  | top => exact absurd h (not_lt.mpr le_top)
  | coe m =>
    cases n with
    | top => unfold cost; positivity
    | coe n =>
      simp only [cost]
      exact pow_lt_pow_right_of_lt_one₀
        (by norm_num) (by norm_num) (by exact_mod_cast h)

lemma cost_nonneg (n) : 0 ≤ cost n := cost_strict.antitone le_top
lemma cost_one (n) : cost n ≤ 1 := (cost_strict.antitone (zero_le : 0 ≤ n)).trans_eq (pow_zero _)

lemma cost_add (m n) : cost (m+n) = cost m * cost n := by
  have coe (k : ℕ) : cost k = (2:ℝ)⁻¹ ^ k := rfl
  cases m <;> cases n <;> simp [← Nat.cast_add, coe, show cost ⊤ = 0 from rfl, pow_add]

lemma ratio_range {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (i : R →+* ℂ) (hi : Function.Injective i)
    (z : ℂ) (x y : R) (hy : y ≠ 0) (e : z * i y = i x)
    (test : ∀ v : FinitePlace, (∀ r, v.abv (i r) ≤ 1) → v.abv z ≤ 1) :
    ∃ r, i r = z := by
  suffices y ∣ x by
    obtain ⟨r,rfl⟩ := this
    exact ⟨r, mul_right_cancel₀ ((map_ne_zero_iff _ hi).mpr hy)
      (by rw [e, map_mul, mul_comm])⟩
  refine (dvd_iff_emultiplicity_le hy).mpr fun p hp => ?_
  let f r := cost (emultiplicity p r)
  have ha : IsNonarchimedean f := fun _ _ =>
    (cost_strict.antitone min_le_emultiplicity_add).trans_eq cost_strict.antitone.map_min
  let v : AbsoluteValue R ℝ := {
    toFun := f
    map_mul' := fun _ _ => by unfold f; rw [emultiplicity_mul hp, cost_add]
    nonneg' := fun _ => cost_nonneg _
    eq_zero' := fun r => ⟨fun h => by
      by_contra hr
      exact finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hp hr)
        (cost_strict.injective h), by rintro rfl; unfold f; rw [emultiplicity_zero_right]; rfl⟩
    add_le' := fun r s => (ha r s).trans <| max_le
      (le_add_of_nonneg_right (cost_nonneg _))
      (le_add_of_nonneg_left (cost_nonneg _)) }
  obtain ⟨w, hw, eq⟩ := Gauss.exists_abs_extension i hi v ha
  have hz : w z ≤ 1 := by
    by_contra! h
    exact h.not_ge (test ⟨w, hw, z, h⟩ (fun r => (eq r).trans_le (cost_one _)))
  by_contra! h
  apply (cost_strict h).not_ge
  change v x ≤ v y
  rw [← eq, ← eq y, ← e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) hz

public theorem is_poly {ι : Type} {b : ι → ℂ} (ai : AlgebraicIndependent ℚ b)
    {z : ℂ} (hz : z ∈ adjoin ℚ (Set.range b))
    (test : ∀ v : FinitePlace, (∀ i, v.abv (b i) ≤ 1) → v.abv z ≤ 1) :
    ∃ P : MvPolynomial ι ℤ, aeval b P = z := by
  let R := MvPolynomial ι ℤ
  let i : R →+* ℂ := (aeval b).toRingHom
  have hi : Function.Injective i := ai.restrictScalars (Int.cast_injective (α := ℚ))
  have ix j : i (X j) = b j := aeval_X ..
  let f : FractionRing R →+* ℂ := IsFractionRing.lift hi
  have feq r : f (algebraMap R _ r) = i r := IsFractionRing.lift_algebraMap hi r
  let K : IntermediateField ℚ ℂ := f.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact ⟨_, map_ratCast f q⟩)
  have le : adjoin ℚ (Set.range b) ≤ K :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr (fun j => ⟨_,(feq _).trans (ix j)⟩))
  obtain ⟨z',rfl⟩ := le hz
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z'
  have ny : y ≠ 0 := nonZeroDivisors.ne_zero hy
  refine ratio_range i hi _ x y ny ?_ (fun v h => test v (fun j => ix j ▸ h _))
  rw [map_div₀, feq, feq, div_mul_cancel₀ _ ((map_ne_zero_iff i hi).mpr ny)]

end OAI.NumberTheory.Transcendence.Schanuel.Places
