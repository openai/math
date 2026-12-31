module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Shell

/-! # Agreement of leading terms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

variable {d : ℕ} {K : Type} [NontriviallyNormedField K] {x y z : Vec d K}

def Lead (x y : Vec d K) : Prop :=
  ∀ i, ‖x i - y i‖ < ‖x i‖

lemma Lead.refl (hx : ∀ i, x i ≠ 0) : Lead x x :=
  fun i => by rw [sub_self,norm_zero]; exact norm_pos_iff.mpr (hx i)

lemma Lead.ne (h : Lead x y) (i) : x i ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (h i))

lemma exp_heights (hx : ∀ i, x i ≠ 0) (i) :
    Real.exp (-heights x i) = ‖x i‖ := by
  rw [heights,neg_neg,Real.exp_log (norm_pos_iff.mpr (hx i))]

variable [IsUltrametricDist K]

lemma Lead.norm (h : Lead x y) (i) : ‖x i‖ = ‖y i‖ := by
  have e := h i
  rw [norm_sub_rev,← dist_eq_norm,← dist_zero_right] at e
  symm
  rw [← dist_zero_right, IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ e.ne,
    max_eq_right e.le, dist_zero_right]

lemma Lead.symm (h : Lead x y) : Lead y x :=
  fun i => by rw [norm_sub_rev,← h.norm]; exact h i

lemma Lead.trans (h : Lead x y) (g : Lead y z) : Lead x z := by
  intro i
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt (h i) ((g i).trans_eq (h.norm i).symm))

lemma Lead.height (h : Lead x y) : heights x = heights y :=
  funext fun i => by simp only [heights,h.norm]

lemma Lead.mem (h : Lead x y) {Ω} (hx : InShell Ω x) : InShell Ω y :=
  ⟨h.symm.ne,h.height ▸ hx.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
