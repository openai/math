module

public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree

/-!
# Line divisor coefficients and counting marks
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F ι : Type} [Field F] [Algebra K F]
variable [Finite ι] [Nonempty ι] (x : ι → F) (P : Place F)

theorem lineDiv_le_iff {x : ι → F} {D : Divisor F} :
    lineDiv x ≤ D ↔ ∀ i, -divs (x i) ≤ D := by
  simp [lineDiv, Finset.sup'_le_iff]

theorem neg_divs_le_lineDiv (i : ι) : -divs (x i) ≤ lineDiv x :=
  lineDiv_le_iff.mp le_rfl i

theorem lineDiv_add_divs_nonneg (i : ι) : 0 ≤ lineDiv x + divs (x i) :=
  neg_le_iff_add_nonneg.mp (neg_divs_le_lineDiv x i)

variable [IsCurve F]

section Support

variable [FinitenessOfSupport]

theorem neg_ord_le_lineDiv (i : ι) : -P.ord (x i) ≤ lineDiv x P := by
  simpa using neg_divs_le_lineDiv x i P

theorem exists_neg_ord_eq_lineDiv : ∃ i, -P.ord (x i) = lineDiv x P := by
  let := Fintype.ofFinite ι
  let val := fun D : Divisor F ↦ D P
  let f := fun i ↦ -divs (x i)
  have he : lineDiv x P = Finset.univ.sup' Finset.univ_nonempty (val ∘ f) :=
    Finset.apply_sup'_eq_sup'_comp _ val fun _ _ ↦ Finsupp.sup_apply ..
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (val ∘ f)
  exact ⟨i, by rw [he, hi]; simp [val, f]⟩

theorem mem_marks_iff {x : ι → F} {P : Place F} :
    P ∈ marks x ↔ ∃ i, -P.ord (x i) < lineDiv x P := by
  constructor
  · rintro ⟨i, j, h⟩
    rcases h.lt_or_gt with hij|hji
    · exact ⟨j, (neg_lt_neg hij).trans_le (neg_ord_le_lineDiv ..)⟩
    · exact ⟨i, (neg_lt_neg hji).trans_le (neg_ord_le_lineDiv ..)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x P
    exact ⟨i, j, by omega⟩

theorem marks_eq_support {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → F) :
    marks x = ((∑ i, (lineDiv x + divs (x i))).support : Set (Place F)) := by
  ext P
  have h (i) : 0 ≤ (lineDiv x + divs (x i)) P := lineDiv_add_divs_nonneg x i P
  rw [mem_marks_iff, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
    ← (Finset.sum_nonneg fun i _ ↦ h i).lt_iff_ne',
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ h i)]
  simp [neg_lt_iff_pos_add]

theorem marks_finite : (marks x).Finite := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support]
  exact Finset.finite_toSet _

end Support

variable [DivisorTheory]

theorem deg_lineDiv_nonneg : 0 ≤ deg (lineDiv x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using deg_nonneg (lineDiv_add_divs_nonneg x i)

theorem marks_ncard_le :
    ((marks x).ncard : ℤ) ≤ (Nat.card ι : ℤ) * deg (lineDiv x) := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support, Set.ncard_coe_finset]
  exact (support_card_le_deg (Finset.sum_nonneg fun i _ ↦ lineDiv_add_divs_nonneg x i)).trans
    (by simp [Nat.card_eq_fintype_card])

end OAI.NumberTheory.Vojta.Unbounded.Four
