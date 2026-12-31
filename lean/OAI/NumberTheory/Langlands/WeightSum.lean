module

public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesAction
import OAI.NumberTheory.Langlands.PlacesTensor
import OAI.NumberTheory.Langlands.AbsDegree

/-!
# Compatibility of place weights in towers
-/

namespace OAI.NumberTheory.Langlands

open Langlands
open Finset Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

public lemma weight_rat (v : Place ℚ) : v.weight = 1 := by
  have h : DenseRange (Rat.cast : ℚ → v.Comp) := by
    have he : (Rat.cast : ℚ → v.Comp) = algebraMap ℚ v.Comp := by
      ext
      simp
    rw [he]
    exact v.denseRange
  simp [weight, absDegree_eq_one_of_dense _ h]

open scoped CompAlgebra in
private lemma weight_sum [Algebra K L] (v : Place K) :
    ∑ w ∈ v.over (algebraMap K L), w.weight = v.weight := by
  have h : ∑ w : v.Above L, absDegree w.val.Comp =
      absDegree v.Comp * finrank K L := by
    rw [← (v.placeFamily L).sum_finrank, mul_sum]
    exact sum_congr rfl fun w _ => (absDegree_mul_finrank _ _).symm
  rw [sum_subtype (p := fun w => w.restrict (algebraMap K L) = v) _ (by simp)]
  unfold weight
  rw [← sum_div, ← Nat.cast_sum, h, ← finrank_mul_finrank ℚ K L,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_right]
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

public lemma sum_weight_over (v : Place K) (f : K →+* L) :
    ∑ w ∈ v.over f, w.weight = v.weight := by
  let := f.toAlgebra
  exact weight_sum v

public lemma weight_le_restrict (w : Place L) (f : K →+* L) :
    w.weight ≤ (w.restrict f).weight := by
  rw [← sum_weight_over _ f]
  exact single_le_sum (fun w _ => w.weight_pos.le) ((w.mem_over _ _).mpr rfl)

public lemma weight_le_one (v : Place K) : v.weight ≤ 1 :=
  (v.weight_le_restrict (algebraMap ℚ K)).trans_eq (weight_rat _)

omit [NumberField K] in
public lemma weight_smul [Algebra K L] (w : Place L) (g : Gal(L/K)) :
    (g • w).weight = w.weight :=
  le_antisymm ((weight_le_restrict (g • w) (g⁻¹).symm.toRingHom).trans_eq
    (congrArg weight (inv_smul_smul g w)))
    (w.weight_le_restrict g.symm.toRingHom)

end Place
namespace FinPlace

public lemma sum_weight_over (v : FinPlace K) (f : K →+* L) :
    ∑ w ∈ v.over f, w.toPlace.weight = v.toPlace.weight := by
  rw [← Place.sum_weight_over _ f]
  refine sum_bij (fun w _ => w.toPlace) (fun w hw => ?_)
    (fun _ _ _ _ => Place.finite.inj) ?_ (fun _ _ => rfl)
  · rw [Place.mem_over]
    exact congrArg Place.finite ((w.mem_over _ _).mp hw)
  rintro (w|w) hw
  · rw [Place.mem_over] at hw
    exact ⟨w, (w.mem_over _ _).mpr (Place.finite.inj hw), rfl⟩
  · rw [Place.mem_over] at hw
    cases hw

end FinPlace

open _root_.NumberField

public lemma Place.sum_weight_infinite (K : Type) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, v.toPlace.weight) = 1 := by
  let q : InfinitePlace ℚ := default
  rw [← q.toPlace.weight_rat, ← q.toPlace.sum_weight_over (algebraMap ℚ K)]
  refine sum_bij (fun v _ => v.toPlace) ?_ (fun _ _ _ _ => infinite.inj) ?_ (fun _ _ => rfl)
  · intro v _
    rw [mem_over]
    exact congrArg infinite (Subsingleton.elim ..)
  rintro (v|v) hv
  · rw [mem_over] at hv
    cases hv
  · exact ⟨v, mem_univ _, rfl⟩

end OAI.NumberTheory.Langlands
