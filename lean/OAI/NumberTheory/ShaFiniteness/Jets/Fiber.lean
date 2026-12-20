module

public import OAI.NumberTheory.ShaFiniteness.Jets.SectionDivisor

/-!
# Divisor of a multiplication fiber

Needed both for Riemann–Roch and for the norm kernel in the residue
argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Divisor

open OAI.NumberTheory.RankCircuits.EC

variable (d : ℕ) [NeZero d]

/-- Pullback along multiplication by `d`, of a single point. -/
def fiber (P : Pt) : Divisor :=
  ∑ g : Grid d, atom (pr (Z.frac d P.up) + g.val)

lemma fiber_apply (P Q) : fiber d P Q = atom P (d • Q) := by
  let R := pr (Z.frac d P.up)
  have hR : d • R = P := by rw [show R = pr _ from rfl, ← map_nsmul]; simp
  rw [fiber, Finsupp.finsetSum_apply]
  change ∑ g : Grid d, atom (R + g.val) Q = _
  by_cases he : d • Q = P
  · let g : Grid d := ⟨Q - R, mem_grid.mpr (by rw [smul_sub, he, hR, sub_self])⟩
    have h : R + g.val = Q := add_sub_cancel ..
    rw [Finset.sum_eq_single g, h, atom_self, he, atom_self]
    · intro g' _ ne
      apply atom_ne
      rw [← h]
      exact fun k => ne (Subtype.ext (add_left_cancel k).symm)
    · simp
  rw [atom_ne he]
  apply Finset.sum_eq_zero
  intro g _
  apply atom_ne
  intro k
  exact he (by rw [k, smul_add, hR, g.val_killed, add_zero])

lemma fiber_nonneg (P) : 0 ≤ fiber d P := by
  intro Q; rw [fiber_apply]; exact atom_nonneg _ _

@[simp] lemma degree_fiber (P) : degree (fiber d P) = (d : ℤ)^2 := by
  simp [fiber, map_sum, Grid.card]

lemma realizes_fiber (E : Geo) (P : Pt) :
    Realizes E ((d:ℤ)^2) (d • -P.up)
      (fun x => E.T.psi (-P.up) (d • x)) (fiber d P) := by
  obtain ⟨D,h⟩ := Realizes.of_sec (E := E)
    (((E.T.sec_psi (-P.up)).pull_nat d).adjust (mul_one _) rfl) (by
      obtain ⟨Q,hQ⟩ := exists_ne P
      intro e
      have := congrFun e (Z.frac d Q.up)
      simp [← sub_eq_add_neg, sub_eq_zero, hQ] at this)
  have he : fiber d P = D := by
    apply eq_of_degree _ (by rw [degree_fiber, h.deg])
    intro Q
    rw [fiber_apply]
    have hQ : 0 ≤ D Q := h.effective Q
    by_cases he : d • Q = P
    · rw [he, atom_self]
      have : D Q ≠ 0 := fun k =>
        (h.ne_iff Q.up).mpr (by simpa) (by simp [he])
      omega
    rwa [atom_ne he]
  rwa [he]

lemma abel_fiber (E : Geo) (P) : abelSum (fiber d P) = d • P := by
  rw [(realizes_fiber d E P).abel]; simp

lemma green_fiber (E : Geo) (w : World) (P) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q, d • Q ≠ P →
      green E w (fiber d P) Q = c * E.delta w (d • Q - P) := by
  obtain ⟨a,ha,h⟩ := (realizes_fiber d E P).norm w
  let z := -P.up
  refine ⟨Real.exp (E.logN w (pr z)) / a, by positivity, ?_⟩
  intro Q hQ
  rw [div_mul_eq_mul_div, eq_div_iff ha.ne', mul_comm, ← pr_up Q, ← h]
  · have e : E.weight w 1 z (d • Q.up) = E.weight w ((d:ℤ)^2) (d • z) Q.up := by
      simpa using E.weight_pull w d 1 z Q.up
    rw [← e]
    simpa [z, sub_eq_add_neg] using E.cost_psi w z (d • Q.up)
  · simp [← sub_eq_add_neg, sub_eq_zero, hQ]

end OAI.NumberTheory.ShaFiniteness.Jets.Divisor
