module

public import OAI.NumberTheory.Langlands.Probe.Monom
import Mathlib.Algebra.BigOperators.Fin

/-!
# Factorization of a monomial at an intermediate exponent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Monom

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem split {n : ℕ} (p : Fin n → G) (hp : 0 ≤ p) (t : G) (ht : 0 ≤ t)
    (h : t ≤ ∑ j, p j) :
    ∃ q : Fin n → G, 0 ≤ q ∧ q ≤ p ∧ ∑ j, q j = t := by
  induction n generalizing t with
  | zero =>
    simp at h
    exact ⟨0, le_rfl, hp, by simp [le_antisymm h ht]⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    let s := min t (p 0)
    have h' : t - s ≤ ∑ j : Fin n, p j.succ := by
      unfold s
      rcases le_total t (p 0) with w | w
      · rw [min_eq_left w, sub_self]
        exact Finset.sum_nonneg fun _ _ => hp _
      · rw [min_eq_right w]
        exact sub_le_iff_le_add'.mpr h
    obtain ⟨q, q0, qp, hq⟩ := ih _ (fun _ => hp _) _ (sub_nonneg.mpr (min_le_left ..)) h'
    refine ⟨Fin.cons s q, ?_, ?_, ?_⟩
    · exact Fin.cases (by simpa [s] using le_min ht (hp 0)) (fun j => by simpa using q0 j)
    · exact Fin.cases (by simp [s]) (fun j => by simpa using qp j)
    · simp [Fin.sum_univ_succ, hq, s]

theorem factor {d : ι → ℕ} {x y z : ι → G} (m : Monom d x z) (h : x ≤ y) (h' : y ≤ z) :
    ∃ (f : Monom d x y) (g : Monom d y z), f.comp g = m := by
  choose q q0 qp hq using fun i =>
    split (m.pow i) (m.nonneg i) _ (sub_nonneg.mpr (h i))
      (by rw [m.degree]; exact sub_le_sub_right (h' i) _)
  refine ⟨⟨q, q0, hq⟩, ⟨m.pow - q, fun i j => sub_nonneg.mpr (qp i j), ?_⟩,
    Monom.ext (add_sub_cancel _ _)⟩
  intro i
  simp [Finset.sum_sub_distrib, m.degree, hq]

end OAI.NumberTheory.Langlands.Probe.Monom
