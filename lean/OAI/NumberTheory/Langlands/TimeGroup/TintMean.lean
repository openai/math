module

public import OAI.NumberTheory.Langlands.TimeGroup.Tint
public import OAI.NumberTheory.Langlands.ArtinMean
public import Mathlib.Algebra.BigOperators.Expect
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Mean price of tinted rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TimeGroup
open _root_.MeasureTheory Function
open scoped BigOperators ENNReal

namespace Credits

variable {ι : Type} {x : ι → ℝ} {X : ι → ℝ≥0∞}

theorem many (h : ∀ i, Credits (x i) (X i)) (hx : Summable x) :
    Credits (∑' i, x i) (∑' i, X i) :=
  have n := fun i => (h i).1
  ⟨tsum_nonneg n,(ENNReal.ofReal_tsum_of_nonneg n hx).trans (tsum_congr fun i => (h i).2)⟩

theorem sum [Fintype ι] (h : ∀ i, Credits (x i) (X i)) :
    Credits (∑ i, x i) (∑ i, X i) := by
  simpa [tsum_fintype] using many h (hasSum_fintype _).summable

theorem avg [Fintype ι] [Nonempty ι] (h : ∀ i, Credits (x i) (X i)) :
    Credits (𝔼 i, x i) ((Nat.card ι : ℝ≥0∞)⁻¹ * ∑' i, X i) := by
  have n : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,div_eq_inv_mul,tsum_fintype,
    Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos n]
  exact (sum h).scale (inv_nonneg.mpr n.le)

end Credits

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

private theorem orbit_avg {c} (hc : c ∈ conjugations K)
    [Fintype (conjugations K)] (a : Gal(K/ℚ) → ℝ) :
    (𝔼 g, a (g*c*g⁻¹)) = 𝔼 d : conjugations K, a d := by
  have : Nonempty (conjugations K) := ⟨⟨c,hc⟩⟩
  have rows (g : Gal(K/ℚ)) : (𝔼 d : conjugations K, a (g*d.val*g⁻¹)) =
      𝔼 d : conjugations K, a d :=
    Fintype.expect_equiv
      { toFun := fun d => ⟨_,conjugations_conj d.property g⟩
        invFun := fun d => ⟨_,conjugations_conj d.property g⁻¹⟩
        left_inv := fun _ => Subtype.ext (by simp [mul_assoc])
        right_inv := fun _ => Subtype.ext (by simp [mul_assoc]) }
      _ _ (fun _ => rfl)
  have cols (d : conjugations K) : (𝔼 g, a (g*d.val*g⁻¹)) = 𝔼 g, a (g*c*g⁻¹) := by
    obtain ⟨j,e⟩ := conjugations_isConj hc d.property
    rw [← e]
    exact Fintype.expect_equiv (Equiv.mulRight j) _ _ (by simp [mul_assoc])
  have q := Finset.expect_comm Finset.univ Finset.univ
    (fun (d : conjugations K) (g : Gal(K/ℚ)) => a (g*d.val*g⁻¹))
  simpa only [rows,cols,Fintype.expect_const] using q

variable (f : TimeGroup Gal(K/ℚ) → ℝ)
  (hf : 0 ≤ f)
include hf

theorem arch_credits {c} (hc : c ∈ conjugations K) (m : Measurable f)
    (reg : TintRegular f) (h : f 1 = 0) :
    Credits (𝔼 g, archPay f (g*c*g⁻¹))
      (∫⁻ z, ENNReal.ofReal (f z) ∂archMean K) := by
  let := Fintype.ofFinite (conjugations K)
  have : Nonempty (conjugations K) := ⟨⟨c,hc⟩⟩
  rw [orbit_avg hc,archMean,lintegral_measureAvg]
  exact Credits.avg fun d =>
    archPay_credits f _ hf m reg h (inv_of_mem_conjugations d.property)

def primeRow (v : FinPlace K) (j : ℤ) : ℝ :=
  let x := j * logPrime v.p
  ∑ g, v.pitchWeight j g * Real.exp (-x/2) * tint f g x

theorem row_credits (v : FinPlace K) (hs : Summable (primeRow f v)) :
    Credits (∑' j, primeRow f v j) (∫⁻ z, ENNReal.ofReal (f z) ∂v.primeLambda) := by
  let b := fun j g => ENNReal.ofReal (v.pitchWeight j g) *
    ENNReal.ofReal (f (v.pitchPoint j g))
  have piece (j g) :
      Credits (v.pitchWeight j g * f (v.pitchPoint j g)) (b j g) :=
    ⟨mul_nonneg (v.pitchWeight_nonneg ..) (hf _), ENNReal.ofReal_mul (v.pitchWeight_nonneg ..)⟩
  let r := fun j => ∑ g, b j g
  have step (j) : Credits (primeRow f v j) (2⁻¹ * (r j + r (-j))) := by
    have inv : (∑ g : Gal(K/ℚ), b (-j) g⁻¹) = r (-j) := Equiv.sum_comp (Equiv.inv _) (b _)
    rw [← inv]
    unfold r
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Credits.sum
    intro g
    have k := ((piece j g).add (piece (-j) g⁻¹)).scale (by norm_num : (0:ℝ) ≤ 2⁻¹)
    rw [v.pitchWeight_inv,v.pitchPoint_inv,ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat] at k
    rw [mul_assoc,tint_mul]
    convert k using 1
    ring!
  have many := Credits.many step hs
  rw [v.lintegral_primeLambda]
  have e : (∑' j, r (-j)) = ∑' j, r j := (Equiv.neg ℤ).tsum_eq _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, e, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul] at many
  exact many

omit hf in
private theorem weight (p : Nat.Primes) (v : AbovePrime K p) :
    ENNReal.ofReal (Place.finite v.val).weight = (Nat.card (AbovePrime K p) : ℝ≥0∞)⁻¹ := by
  have : Nonempty (AbovePrime K p) := ⟨v⟩
  have w : (∑ _z : AbovePrime K p, (Place.finite v.val).weight) = 1 := by
    rw [← FinPlace.sum_weight_abovePrime K p]
    exact Finset.sum_congr rfl (fun z _ =>
      FinPlace.weight_eq_of_p_eq (v.property.trans z.property.symm))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  rw [← inv_eq_of_mul_eq_one_right w, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, Nat.card_eq_fintype_card]

theorem prime_credits
    (hs : {q : FinPlace K × ℤ | primeRow f q.1 q.2 ≠ 0}.Finite) :
    Credits (∑' v : FinPlace K, (Place.finite v).weight * ∑' j, primeRow f v j)
      (∫⁻ z, ENNReal.ofReal (f z) ∂Measure.sum (primeMean K)) := by
  let μ (v : FinPlace K) := ∫⁻ z, ENNReal.ofReal (f z) ∂v.primeLambda
  have e : (∑' v : FinPlace K, ENNReal.ofReal (Place.finite v).weight * μ v) =
      ∫⁻ z, ENNReal.ofReal (f z) ∂Measure.sum (primeMean K) := by
    rw [← ENNReal.tsum_fiberwise _ FinPlace.p, lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    rw [primeMean, lintegral_measureAvg, ← ENNReal.tsum_mul_left]
    exact tsum_congr (fun v : AbovePrime K p => congrArg (· * μ v.val) (weight p v))
  rw [← e]
  apply Credits.many
  · intro v
    refine (row_credits f hf v (summable_of_hasFiniteSupport
      ((hs.image Prod.snd).subset ?_))).scale (Place.weight_pos _).le
    exact fun j hj => ⟨(v,j),hj,rfl⟩
  · refine summable_of_hasFiniteSupport ((hs.image Prod.fst).subset ?_)
    intro v hv
    by_contra h
    have z (j) : primeRow f v j = 0 := by
      by_contra n
      exact h ⟨(v,j),n,rfl⟩
    exact hv (by simp [z])

end OAI.NumberTheory.Langlands.TimeGroup
