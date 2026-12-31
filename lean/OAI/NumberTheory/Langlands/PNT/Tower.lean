module

public import OAI.NumberTheory.Langlands.PNT.Grouping
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.WeightSum

/-! Exact lifting through towers of fields. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {E : Type} [AddCommMonoid E]

lemma grouping_over (f : K →+* L) (w : FinPlace L → E) :
    Grouping (overPrimes L) (overPrimes K) w (fun v => ∑ u ∈ v.over f, w u) :=
  ⟨fun u => u.restrict f, fun v => v.over f, by simp [FinPlace.p_restrict],
    fun u v => u.mem_over .., fun _ => rfl⟩

lemma sum_placesOver_tower (f : K →+* L) (p : Nat.Primes) (w : FinPlace L → E) :
    ∑ u ∈ FinPlace.placesOver L p, w u =
      ∑ v ∈ FinPlace.placesOver K p, ∑ u ∈ v.over f, w u := by
  classical
  have hm : ∀ u ∈ FinPlace.placesOver L p, u.restrict f ∈ FinPlace.placesOver K p := by
    simp [FinPlace.p_restrict]
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  have he : {u ∈ FinPlace.placesOver L p | u.restrict f = v} = v.over f := by
    ext u
    simp only [mem_filter, FinPlace.mem_placesOver, FinPlace.mem_over] at hv ⊢
    exact and_iff_right_of_imp fun h => by rw [← FinPlace.p_restrict u f, h, hv]
  rw [he]

variable [Module ℝ E]

lemma sum_over_lift (f : K →+* L) (w : FinPlace K → E) (v : FinPlace K) :
    ∑ u ∈ v.over f, u.toPlace.weight • w (u.restrict f) =
      v.toPlace.weight • w v := by
  rw [← v.sum_weight_over f, sum_smul]
  exact sum_congr rfl fun u hu => by rw [(u.mem_over _ _).mp hu]

lemma sum_placesOver_lift (f : K →+* L) (p : Nat.Primes) (w : FinPlace K → E) :
    ∑ u ∈ FinPlace.placesOver L p, u.toPlace.weight • w (u.restrict f) =
      ∑ v ∈ FinPlace.placesOver K p, v.toPlace.weight • w v := by
  rw [sum_placesOver_tower f]
  exact sum_congr rfl fun _ _ => sum_over_lift ..

lemma grouping_lift (f : K →+* L) (w : FinPlace K → E) :
    Grouping (overPrimes L) (overPrimes K)
      (fun u => u.toPlace.weight • w (u.restrict f)) (fun v => v.toPlace.weight • w v) := by
  simpa only [sum_over_lift] using
    grouping_over f (fun u => u.toPlace.weight • w (u.restrict f))

end OAI.NumberTheory.Langlands.PNT
