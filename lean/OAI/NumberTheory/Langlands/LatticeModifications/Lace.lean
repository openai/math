module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Bands.Heis
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper

/-!
# Pole costs for upper gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Escape.Bands.Strip

variable {n : ℕ} {E A : Type} {b : Bands n}

section
variable [CommRing A]

lemma unitri_det {x : Matrix (Fin n) (Fin n) A} (w : Fin n → ℤ)
    (hd : ∀ i, x i i = 1) (hz : ∀ i j, i ≠ j → w i ≤ w j → x i j = 0) :
    x.det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [hd]
  · intro σ _ h
    have : ∃ i, σ i ≠ i ∧ w (σ i) ≤ w i := by
      by_contra! g
      obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
        by_contra! k
        exact h (Equiv.ext k)
      refine (Equiv.sum_comp σ w).symm.not_lt (Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, g j hj⟩)
      intro i _
      by_cases e : σ i = i
      · rw [e]
      · exact (g i e).le
    obtain ⟨i, h1, h2⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    exact hz _ _ h1 h2

lemma det_u (x : b.Strip E A) (e) : (Gauge.matrix x.u e).det = 1 := by
  rw [matrix_u]
  apply unitri_det b.wt
  · intro i
    simp [m_apply]
  · intro i j he h
    simp [he, m_apply, not_lt.mpr h]

end

variable [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

lemma clean {x : b.Strip E A} {d} (hd : 0 ≤ d)
    (hx : ∀ r e, ‖x r e‖ ≤ Real.exp d) : x.u.Clean (2*d) := by
  have h : (m x).Pole d := by
    intro e i j
    rw [m_apply]
    split
    · exact hx _ _
    · simpa using (Real.exp_pos d).le
  rw [two_mul]
  have i : MatFamily.Pole (1 : MatFamily n E A) (d+d) :=
    .mono .one (by positivity)
  have j := h.mono (le_add_of_nonneg_right hd)
  constructor
  · rw [Gauge.Balanced, ← u_negated]; simp only [det_u, norm_one]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · rw [Gauge.Pole, matrix_u, matrix_u_inv]
    exact ⟨i.add j, i.add (j.neg.add (h.mul h))⟩

end Escape.Bands.Strip

namespace Step

open Gauge
open Classical

variable {n : ℕ} {E A : Type} (s : Step n E)

lemma upper_det [CommRing A] (x : s.UpperIdx → A) (e) :
    (matrix (s.upper x) e).det = 1 := by
  rw [matrix_upper]
  apply Escape.Bands.Strip.unitri_det (fun i => if s.High e i then 1 else 0)
  · intro i; simp [off]
  · intro i j ne h
    have hne : ¬ (s.High e i ∧ ¬ s.High e j) := by
      rintro ⟨h₁, h₂⟩; simp [h₁, h₂] at h
    simp [off, ne, hne]

lemma upper_clean [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    {b : ℝ} (hb : 0 ≤ b) {x : s.UpperIdx → A} (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    (s.upper x).Clean b := by
  constructor
  · rw [Gauge.Balanced, ← upper_neg]
    simp [upper_det]
  · have h (y : s.UpperIdx → A) (hy : ∀ i, ‖y i‖ ≤ Real.exp b) :
        (matrix (s.upper y)).Pole b := by
      rw [matrix_upper]
      refine .add (.mono .one hb) ?_
      intro e i j
      simp only [off, Matrix.of_apply]
      split
      · exact hy _
      · rw [norm_zero]; positivity
    rw [Pole, ← upper_neg]
    exact ⟨h _ hx, h _ (fun i => by simpa using hx i)⟩

end Step

end OAI.NumberTheory.Langlands.LatticeModifications
