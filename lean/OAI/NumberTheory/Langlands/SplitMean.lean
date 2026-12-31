module

public import OAI.NumberTheory.Langlands.BraidAnchor
public import OAI.NumberTheory.Langlands.ArtinMean
public import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Archimedean and prime pieces

`artinLambda` splits into the continuous part at non-prime times, and atoms
at prime times. The mean prime terms agree with sector averages on the base.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open _root_.MeasureTheory Set Filter
open scoped ENNReal

lemma lintegral_eq_measureAvg_of_uniform
    {X ι Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Finite ι]
    {μ : Measure X} (s : X → ι)
    (hs : ∀ i, MeasurableSet {x | s x = i})
    (hm : ∀ i, μ {x | s x = i} = (Nat.card ι : ℝ≥0∞)⁻¹)
    (ν : ι → Measure Y) (f : Y → ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, f y ∂ν (s x) ∂μ) = ∫⁻ y, f y ∂measureAvg ν := by
  have h : Pairwise (Function.onFun Disjoint (fun i => {x | s x = i})) :=
    fun _ _ h => disjoint_left.mpr (fun _ hi hj => h (Eq.trans (Eq.symm hi) hj))
  have hun : ⋃ i, {x | s x = i} = univ := by ext; simp
  rw [← setLIntegral_univ, ← hun, lintegral_iUnion hs h,
      lintegral_measureAvg, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← hm i, mul_comm, ← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hs i)] with x (hx : s x = i)
  rw [hx]

namespace TimeGroup

open Langlands

lemma countable_primeTimes : primeTimes.Countable := by
  refine (countable_range (fun q : Nat.Primes × ℤ => q.2 * logPrime q.1)).mono ?_
  rintro t ⟨p,j,rfl⟩
  exact ⟨(p,j),rfl⟩

lemma zero_mem_primeTimes : 0 ∈ primeTimes :=
  ⟨⟨2,Nat.prime_two⟩, 0, by simp⟩

lemma measurable_archSet (G : Type) [MeasurableSpace G] :
    MeasurableSet (archSet G) :=
  countable_primeTimes.measurableSet.compl.preimage (continuous_id.toAdd.measurable.comp measurable_fst)

variable {K : Type} [Field K] [NumberField K]

lemma archSet_mem_archLambda (c : Gal(K/ℚ)) : archSet _ ∈ ae (archLambda c) :=
  archLambda_ae_time c (P := fun t => t ∉ primeTimes) (by simpa [ae_iff] using countable_primeTimes.measure_zero volume)

lemma archSet_mem_archMean : archSet _ ∈ ae (archMean K) :=
  (ae_measureAvg _).mpr (fun _ => archSet_mem_archLambda _)

variable [IsGalois ℚ K]

lemma primeMean_le (p : Nat.Primes) : primeMean K p ≤ artinLambda K :=
  (Measure.le_sum _ p).trans
    (fun s => by rw [artinLambda, Measure.add_apply]; exact le_add_self)
lemma archSet_null_primeLambda (v : FinPlace K) :
    v.primeLambda (archSet _) = 0 := by
  by_contra h
  obtain ⟨j,g,hz,-⟩ := (v.primeLambda_pos _).mp (pos_iff_ne_zero.mpr h)
  exact hz ⟨_,_,rfl⟩

lemma archSet_null_primeMean (p : Nat.Primes) :
    primeMean K p (archSet _) = 0 :=
  (measureAvg_zero_iff _ _).mpr (fun _ => archSet_null_primeLambda _)

lemma restrict_artinLambda_archSet :
    (artinLambda K).restrict (archSet _) = archMean K := by
  rw [artinLambda, Measure.restrict_add,
    Measure.restrict_eq_self_of_ae_mem (s := archSet _) archSet_mem_archMean]
  have h : Measure.sum (primeMean K) (archSet _) = 0 := by
    rw [Measure.sum_apply _ (measurable_archSet _)]
    simp only [archSet_null_primeMean, tsum_zero]
  rw [Measure.restrict_eq_zero.mpr h, add_zero]

lemma restrict_artinLambda_compl :
    (artinLambda K).restrict (archSet _)ᶜ = Measure.sum (primeMean K) := by
  have h : archSet _ ∈ ae (archMean K) := archSet_mem_archMean
  rw [artinLambda, Measure.restrict_add, Measure.restrict_eq_zero.mpr h, zero_add]
  apply Measure.restrict_eq_self_of_ae_mem
  change (archSet _)ᶜ ∈ ae _
  rw [mem_ae_iff, compl_compl, Measure.sum_apply _ (measurable_archSet _)]
  simp only [archSet_null_primeMean, tsum_zero]
end TimeGroup

namespace Base

open TimeGroup

private lemma weight_uniform {F : GField} {p : Nat.Primes}
    (v : AbovePrime F p) :
    (Place.finite v.val).weight = (Nat.card (AbovePrime F p) : ℝ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← FinPlace.sum_weight_abovePrime F p]
  exact Finset.sum_congr rfl fun u _ =>
    FinPlace.weight_eq_of_p_eq (v.property.trans u.property.symm)

variable (B : Base) [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma lintegral_sector_primeLambda (F : GField) (p : Nat.Primes)
    (f : TimeGroup F.G → ℝ≥0∞) :
    (∫⁻ e, ∫⁻ z, f z ∂(B.sector p e F).primeLambda ∂(B.prime p).law) =
      ∫⁻ z, f z ∂primeMean F p := by
  let s (e : (B.prime p).Eval) : AbovePrime F p := ⟨B.sector p e F, B.p_sector p e F⟩
  have he (i : AbovePrime F p) :
      {e | s e = i} = {e | B.sector p e F = i.val} :=
    Set.ext fun _ => Subtype.val_injective.eq_iff.symm
  refine lintegral_eq_measureAvg_of_uniform s ?_ ?_ (fun i => i.val.primeLambda) f
  · intro i
    rw [he]
    exact (B.isLocallyConstant_sector p F {i.val}).measurableSet
  · intro i
    have : Nonempty (AbovePrime F p) := ⟨i⟩
    rw [he, ← ofReal_measureReal, B.prob_sector p i.val i.property,
      weight_uniform i, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]

end Base
end OAI.NumberTheory.Langlands
