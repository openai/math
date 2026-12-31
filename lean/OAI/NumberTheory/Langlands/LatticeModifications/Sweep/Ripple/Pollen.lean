module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Waft

/-!
# Reading the pooled origin
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Peak Filter Topology

namespace Ripple

variable {M G : Type*}

/-- The fitted origin is determined by wet tests on each piece of a
fine mask partition. Thus tests with arbitrarily good approximations
may be used, even if their static-width slopes tend to infinity. -/
lemma read_origin {g : M → Ripple} {m} {z : ℂ} {p}
    (hp : (g m).Fits p)
    (approx : ∀ ε, 0 < ε → ∃ (r : Rain M G),
      (∃ c, Pools g m c r) ∧
      ∀ i, (∃ q, (g (r.mask i)).Fits q) ∧
        ∃ b, (g (r.mask i)).Wet b (fun u => dist u z ≤ ε)) :
    ev p 0 0 = z := by
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε pos
  rw [zero_add]
  obtain ⟨r,⟨c,pool⟩,pieces⟩ := approx ε pos
  choose q F using fun i => (pieces i).1
  rw [pools_origin pool hp F]
  conv_lhs => rhs; rw [← r.read_const z]
  apply r.dist_read
  intro i
  obtain ⟨b,w⟩ := (pieces i).2
  exact le_of_tendsto ((panel_zero (q i) b).dist tendsto_const_nhds) (fit_eventually (F i) _ w)

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
