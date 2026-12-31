module

public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Integer phases and unit bands
-/

public section

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}} (P : Price C) {X Y Z : C} {p : ℝ}

lemma mass_lower_of_ext_high (h : C.ext X Y Z) (hh : P.High p X) :
    P.mass (P.lower p Y) = P.mass (P.lower p Z) := by
  have hz := P.cut p Z
  obtain ⟨A, h₁, h₂⟩ := h.assoc' hz.ext
  have hy : P.IsCut p A Y (P.lower p Z) :=
    ⟨P.high_ext h₂ hh hz.high, hz.low, h₁⟩
  exact P.mass_iso hy.lower.some

namespace IsIntegral

variable {P} (h : P.IsIntegral)
include h

lemma high_iff {k : ℤ} (hp : k ≤ p) (hp' : p < k + 1) :
    P.High p X ↔ P.High k X :=
  ⟨fun hx => P.high_mono hx hp, fun hx => h _ _ hx hp'⟩

lemma low_iff {k : ℤ} (hp : k ≤ p) (hp' : p < k + 1) :
    P.Low p X ↔ P.Low k X :=
  ⟨fun hx => P.low_of_orth (fun _ hy => P.orth (h k _ hy hp') hx),
    fun hx => P.low_mono hx hp⟩

lemma high_iff_ge {k : ℤ} : P.High k X ↔ P.Ge (k + 1 : ℝ) X :=
  ⟨fun hx => h _ _ hx, fun hx => hx (lt_add_one _)⟩

lemma high_floor : P.High p X ↔ P.High ⌊p⌋ X :=
  h.high_iff (Int.floor_le _) (Int.lt_floor_add_one _)

lemma low_floor : P.Low p X ↔ P.Low ⌊p⌋ X :=
  h.low_iff (Int.floor_le _) (Int.lt_floor_add_one _)

lemma cut_iff {k : ℤ} (hp : k ≤ p) (hp' : p < k + 1) :
    P.IsCut p X Y Z ↔ P.IsCut k X Y Z :=
  and_congr (h.high_iff hp hp') (and_congr (h.low_iff hp hp') Iff.rfl)

lemma mass_lower_eq {k : ℤ} (hp : k ≤ p) (hp' : p < k + 1) (X : C) :
    P.mass (P.lower p X) = P.mass (P.lower k X) :=
  P.mass_iso ((h.cut_iff hp hp').mpr (P.cut k X)).lower.some

lemma regular : P.Regular := by
  intro X t
  have ht := Int.lt_floor_add_one t
  have h0 := Int.floor_le t
  refine continuousWithinAt_const (b := P.mass (P.lower ⌊t⌋ X)) |>.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with q hq hq'
    exact h.mass_lower_eq (h0.trans hq) hq' X
  · exact h.mass_lower_eq h0 ht X

end IsIntegral
end OAI.NumberTheory.Langlands.Price
