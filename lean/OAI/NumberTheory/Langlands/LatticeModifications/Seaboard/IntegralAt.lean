module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Arithmetic rings of coefficients

For a number field `E` and a finite set of nonarchimedean places,
the ring of elements integral at these places is principal.
In the applications to marker geometry we use the splitter `E`
and the places of a finite lineup of donors.
The proof is elementary: for an ideal, choose one element simultaneously
maximizing the valuations. Combine placewise maxima using Chinese remainders.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seaboard

open Set

open IsDedekindDomain _root_.NumberField

variable {E : Type} [Field E] [NumberField E]
variable (T : Set (FinPlace E))

def integralAt : Subring E :=
  ⨅ v : T, (v.val.valuation E).integer

lemma mem_integralAt {x : E} : x ∈ integralAt T ↔ ∀ v : T, v.val.valuation E x ≤ 1 := by
  rw [integralAt, Subring.mem_iInf]
  rfl

lemma abv_le (v : T) (x : integralAt T) : v.val.toPlace.abv (x : E) ≤ 1 :=
  (v.val.abv_le_one_iff _).mpr ((mem_integralAt T).mp x.property v)

private lemma local_max (I : Ideal (integralAt T)) (v : T) :
    ∃ x : I, ∀ y : I, v.val.valuation E (y.val : E) ≤ v.val.valuation E (x.val : E) := by
  let f : I → { c : WithZero (Multiplicative ℤ) // c ≤ 1 } :=
    fun x => ⟨v.val.valuation E (x.val : E), (mem_integralAt T).mp x.val.property v⟩
  obtain ⟨x, hx⟩ := wellFounded_gt.min_mem (range f) (range_nonempty _)
  refine ⟨x, fun y => ?_⟩
  change f y ≤ f x
  rw [hx]
  exact not_lt.mp (wellFounded_gt.not_lt_min (range f) (mem_range_self y))

variable [Finite T]

private lemma selector (v : T) :
    ∃ a : integralAt T, v.val.valuation E (a : E) = 1 ∧
      ∀ w : T, w ≠ v → w.val.valuation E (a : E) < 1 := by
  classical
  cases nonempty_fintype T
  have hc : IsCoprime v.val.asIdeal (⨅ w ∈ Finset.univ.erase v, w.val.asIdeal) :=
    Ideal.isCoprime_biInf fun w hw => v.val.isCoprime_of_ne w.val
      (fun e => (Finset.mem_erase.mp hw).1 (Subtype.ext e.symm))
  obtain ⟨b, hb, a, ha, eq⟩ := Ideal.isCoprime_iff_exists.mp hc
  refine ⟨⟨algebraMap (𝓞 E) E a, (mem_integralAt T).mpr fun w => w.val.valuation_le_one a⟩, ?_, ?_⟩
  · exact v.val.valuation_eq_one_iff_notMem.mpr fun hx =>
      v.val.isPrime.one_notMem (eq ▸ v.val.asIdeal.add_mem hb hx)
  · intro w hw
    apply (w.val.valuation_lt_one_iff_mem a).mpr
    simp only [Ideal.mem_iInf] at ha
    exact ha w (by simp [hw])

private lemma all_max (I : Ideal (integralAt T)) (x₀ : I) (hx₀ : (x₀.val : E) ≠ 0) :
    ∃ z : integralAt T, z ∈ I ∧ (z : E) ≠ 0 ∧
      ∀ (v : T) (y : I), v.val.valuation E (y.val : E) ≤ v.val.valuation E (z : E) := by
  classical
  cases isEmpty_or_nonempty T
  · exact ⟨x₀.val, x₀.property, hx₀, fun v => isEmptyElim v⟩
  cases nonempty_fintype T
  choose x h using local_max T I
  choose a hon hoff using selector T
  let z := ∑ w, a w * (x w).val
  have hp (v : T) : 0 < v.val.valuation E ((x v).val : E) :=
    ((v.val.valuation E).pos_iff.mpr hx₀).trans_le (h v x₀)
  have hv (v : T) :
      v.val.valuation E (z : E) = v.val.valuation E ((x v).val : E) := by
    simp only [z, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_univ v), map_mul, hon, one_mul]
    intro w hw
    rw [map_mul, map_mul, hon]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hoff w v (by simpa [eq_comm] using hw))
      (h v (x w)) zero_le (hp v)
  refine ⟨z, I.sum_mem fun w _ => I.mul_mem_left _ (x w).property, ?_,
    fun v y => (h v y).trans (hv v).ge⟩
  obtain ⟨v⟩ := ‹Nonempty T›
  exact (v.val.valuation E).pos_iff.mp ((hp v).trans_eq (hv v).symm)

instance integralAt_pid : IsPrincipalIdealRing (integralAt T) := by
  constructor
  intro I
  rcases eq_or_ne I ⊥ with rfl | h
  · infer_instance
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨z, hz, hz0, hv⟩ := all_max T I ⟨x, hx⟩ (fun he => hx0 (Subtype.ext he))
  refine ⟨z, le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr hz))⟩
  intro y hy
  have ha : (y : E) / z ∈ integralAt T := (mem_integralAt T).mpr fun v => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hv v ⟨y, hy⟩) zero_le
  exact Submodule.mem_span_singleton.mpr ⟨⟨_, ha⟩, Subtype.ext (div_mul_cancel₀ _ hz0)⟩

omit [Finite T] in
/-- Characterization of the arithmetic coefficient ring. -/
lemma integralAt_iff (x : E) :
    x ∈ integralAt T ↔ ∀ v ∈ T, v.toPlace.abv x ≤ 1 := by
  simp only [mem_integralAt, Subtype.forall, FinPlace.abv_le_one_iff]

end OAI.NumberTheory.Langlands.LatticeModifications.Seaboard
