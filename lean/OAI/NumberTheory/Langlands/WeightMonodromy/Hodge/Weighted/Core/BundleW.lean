module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ScoreW

/-!
# Bundle approximations

Adjust the approximation field by taking compositum with
the coefficient number field and rescaling. Also handle the degenerate
case where there are no cheap approximants: we still need a slip
working for multiplier 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real Module ArithmeticGeometry.Langlands.WeilHeightFacts

namespace Core

open ArithmeticGeometry.Langlands

variable [WeilHeightFacts] {p : ℕ} [Fact p.Prime] (c : Core p)
  {b k : ℕ} (le : k ≤ b) {R : ℝ}

def enlarge : ℝ := finrank ℚ c.E * (1 + weilHeight c.γ)

lemma enlarge_pos : 0 < c.enlarge := by
  have h : (0 : ℝ) < finrank ℚ c.E := Nat.cast_pos.mpr finrank_pos
  exact mul_pos h (add_pos_of_pos_of_nonneg zero_lt_one (weilHeight_nonneg _))

private theorem enlarged {D : Type} [Field D] [NumberField D] {d : ℕ}
    (hd : finrank ℚ D ≤ finrank ℚ c.E * d)
    (i : c.E →+* D)
    (hd' : (d : ℝ) ≤ R) :
    let Cheap (a : D) := finrank ℚ D * (1 + weilHeight a) ≤ c.enlarge * R
    Cheap 1 ∧ ∀ z : D, d * (1 + weilHeight z) ≤ R → Cheap (z * i c.γ) := by
  have h {s : ℝ} (hs : 0 ≤ s) (hs' : d * s ≤ R) :
      finrank ℚ D * (s * (1 + weilHeight c.γ)) ≤ c.enlarge * R := by
    have h' := add_nonneg zero_le_one (weilHeight_nonneg c.γ)
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd)
      (mul_nonneg hs h')).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs' c.enlarge_pos.le)
    rw [Nat.cast_mul,enlarge]; exact le_of_eq (by ring)
  dsimp
  constructor
  · apply le_trans _ (h zero_le_one (by rwa [mul_one]))
    rw [weilHeight_one,one_mul]
    gcongr
    exact weilHeight_nonneg _
  · intro z hz
    apply le_trans _ (h (add_nonneg zero_le_one (weilHeight_nonneg z)) hz)
    gcongr
    have g := weilHeight_mul_le (Algebra.IsAlgebraic.isAlgebraic z)
      (Algebra.IsAlgebraic.isAlgebraic (i c.γ))
    rw [weilHeight_map] at g
    linarith only [g,mul_nonneg (weilHeight_nonneg z) (weilHeight_nonneg c.γ)]

include le in
theorem bundleW (F : IntermediateField ℚ (QpBar p))
    [FiniteDimensional ℚ F] (hR : 1 ≤ R) :
    ∃ x : Slip c.K b k, x.cost x 1 ≤ 20000 * (c.enlarge * R) ∧
      ∀ z ∈ F, finrank ℚ F * (1 + weilHeight z) ≤ R →
        ∀ u, c.Near b (z * c.emb c.γ) u → x.cost x u ≤ 20000 * (c.enlarge * R) := by
  by_cases hf : (finrank ℚ F : ℝ) ≤ R
  · let j := c.emb.toRatAlgHom
    let G := j.fieldRange
    let D := G ⊔ F
    have : FiniteDimensional ℚ G :=
      FiniteDimensional.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
    have hg : finrank ℚ c.E = finrank ℚ G :=
      j.equivFieldRange.toLinearEquiv.finrank_eq
    have fd : FiniteDimensional ℚ D := inferInstance
    have : NumberField D := { to_finiteDimensional := fd }
    let σ := D.val.toRingHom
    let i := c.emb.codRestrict D (fun a => (le_sup_left (a := G) (b := F)) ⟨a,rfl⟩)
    have hd : finrank ℚ D ≤ finrank ℚ c.E * finrank ℚ F := by
      rw [hg]
      exact IntermediateField.finrank_sup_le ..
    obtain ⟨one,mul⟩ := c.enlarged hd i hf
    obtain ⟨x,hx⟩ := c.slip_w σ i (fun _ => rfl) (c.enlarge * R) le
    refine ⟨x,hx _ _ one (c.near_of_eq (by simp)),?_⟩
    intro z hz hcheap u hu
    let z' : D := ⟨z,le_sup_right (a := G) hz⟩
    apply hx _ _ (mul z' _) (by rw [map_mul]; exact hu)
    rw [← weilHeight_map σ z']
    exact hcheap
  · obtain ⟨x,hx⟩ := c.slip_w c.emb (RingHom.id _) (fun _ => rfl) (c.enlarge * R) le
    obtain ⟨one,-⟩ := c.enlarged (d := 1) (by rw [mul_one]) (RingHom.id _) (R := R)
      (by rwa [Nat.cast_one])
    refine ⟨x,hx _ _ one (c.near_of_eq (by simp)),?_⟩
    intro z hz hcheap
    exact (hf ((le_mul_of_one_le_right (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (weilHeight_nonneg z))).trans hcheap)).elim

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
