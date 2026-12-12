module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Degree
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Origin
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FunctionFieldWitness

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

private lemma coord_ratio {E : Type} [Field E] {f : Fin 4 → E} (hne : f 0 ≠ 0)
    (hsum : ∑ i, f i = 0) : coords (ratios f) = fun i => f i / f 0 := by
  simp only [Fin.sum_univ_four] at hsum
  funext i
  fin_cases i
  · exact (div_self hne).symm
  · rfl
  · rfl
  · change -1 - f 1 / f 0 - f 2 / f 0 = f 3 / f 0
    rw [← div_self hne, ← neg_div, ← sub_div, ← sub_div]
    congr 1
    linear_combination -hsum

private lemma marks_equiv {G : Type} [Field G] [Algebra K G]
    (e : G ≃ₐ[K] F) (f : Fin 4 → G) :
    (marks f).ncard = (marks (e ∘ f)).ncard := by
  change _ = (placeEquiv e ⁻¹' marks f).ncard
  rw [← Set.ncard_image_of_injective (placeEquiv e ⁻¹' marks f) (placeEquiv e).injective,
    Set.image_preimage_eq _ (placeEquiv e).surjective]

private lemma taut (s : Curve) : Witness (lineDiv s.f) s.r s.poly s.f where
  ne := s.f_ne_zero
  line := rfl
  sum := by simp [Fin.sum_univ_four, Curve.f, coords]
  eqn := by
    have e : ratios s.f = s.χ := by
      funext i
      fin_cases i <;> simp [ratios, Curve.f, coords]
    rw [e, s.aeval_poly]
  count := rfl

variable [RiemannRochBounds]

private lemma from_witness [IsCurve F] (s : Curve)
    {D : Divisor F} (hd : deg D = s.m) {r : ℕ} {f : Fin 4 → F}
    (h : Witness D r s.poly f) : s.g = genus F ∧ s.r = r := by
  have hw := h.shift (h.ne 0)
  rw [← coord_ratio (h.ne 0) h.sum] at hw
  obtain ⟨e, he⟩ := s.exists_equiv h.eqn (by rw [hw.line, map_add, deg_divs, zero_add, hd])
  refine ⟨genus_eq_of_equiv e, ?_⟩
  have map : e ∘ s.f = coords (ratios f) := by
    rw [← he]
    exact funext (map_coords e s.χ)
  rw [Curve.r, marks_equiv e, map, hw.count]

/-- The test detects precisely normalization genus zero or one (as specified)
and the number of marked points on the normalization. -/
public theorem test_iff (s : Curve) (g r : ℕ) :
    test g s.m r s.poly ↔ g ≤ 1 ∧ s.g = g ∧ s.r = r := by
  constructor
  · rintro ⟨a, b, src, h⟩
    obtain ⟨E, _, _, _, O, ⟨M⟩⟩ := src.realize
    obtain ⟨f, hf⟩ := M.exists_witness_iff.mpr h
    obtain ⟨hg, hr⟩ := from_witness s (by simp) hf
    refine ⟨?_, hg.trans M.genus_eq, hr⟩
    rcases src with h0 | ⟨h1, _⟩ <;> omega
  · rintro ⟨low, hg, rfl⟩
    obtain ⟨O, x, ne, eq⟩ := move_to_point (hg.trans_le low) s.m_pos s.deg_lineDiv
    obtain ⟨a, b, ⟨M⟩⟩ := exists_model low hg O
    have w := (taut s).shift ne
    rw [eq] at w
    exact ⟨a, b, M.source, M.exists_witness_iff.mp ⟨_, w⟩⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
