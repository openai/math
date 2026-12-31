module

public import OAI.NumberTheory.Langlands.Param.FixedDefs
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.ParamBasic

/-!
# Fixed-part trace for a parameter factoring through a finite group
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Param

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type*} [Group H] [Finite H]

private lemma average [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (f : G →* H) (hf : Function.Surjective f) (χ : H → ℂ)
    (hc : Continuous (χ ∘ f)) :
    ∫ x, χ (f x) ∂haarProb G = (∑ᶠ y, χ y) / Nat.card H := by
  let := Fintype.ofFinite H
  choose s hs using hf
  have hm (y : H) : ∫ x, χ (f (s y * x)) ∂haarProb G = ∫ x, χ (f x) ∂haarProb G :=
    integral_mul_left_eq_self (χ ∘ f) _
  rw [eq_div_iff (by exact_mod_cast Nat.card_pos.ne'), Nat.card_eq_fintype_card, mul_comm,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  simp_rw [← Finset.sum_congr (s₂ := Finset.univ) rfl (fun y _ ↦ hm y)]
  rw [← integral_finsetSum]
  · have he (x : G) : ∑ y, χ (f (s y * x)) = ∑ᶠ y, χ y := by
      simp only [map_mul, hs, finsum_eq_sum_of_fintype]
      exact Equiv.sum_comp (Equiv.mulRight (f x)) χ
    simp [he, -map_mul]
  · exact fun y _ ↦ (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

lemma char_fixed_image (P : Param G) (f : G →* H) (χ : H → ℂ)
    (hχ : ∀ g, P.char g = χ (f g))
    (S : Subgroup G) [S.Normal] [CompactSpace S] (T : Subgroup H)
    (ht : S.map f = T) (g : G) :
    (P.fixed S).char g =
    (∑ᶠ t : T, χ (t * f g)) / Nat.card T := by
  borelize G
  subst T
  let j : S →* S.map f :=
    (f.comp S.subtype).codRestrict _ (fun x ↦ ⟨_,x.property,rfl⟩)
  have hj : Function.Surjective j := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have he (x : S) : χ (j x * f g) = P.char (g * x) := by
    rw [char_mul_comm, hχ, map_mul]
    rfl
  rw [char_fixed_eq_integral, ← average j hj (fun t ↦ χ (t * f g))]
  · simp only [he]
  · simp only [Function.comp_def, he]
    exact P.continuous_char.comp (continuous_const.mul continuous_subtype_val)

end OAI.NumberTheory.Langlands.Param
