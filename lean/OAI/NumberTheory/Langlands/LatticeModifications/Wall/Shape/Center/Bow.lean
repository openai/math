module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Graph
public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Hem
import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Retune

/-!
# Selecting the polynomial with prescribed coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}
variable (c : S.Center)

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

private lemma panels_normal (B : Regalia S.Panel) :
    aeval c.panels (B.normal (X (R := ℚ)) 0) = B.normal c.panels 0 := by
  change (aeval (R := ℚ) c.panels).toRingHom _ = _
  rw [B.map_normal,map_zero]
  congr
  exact funext fun i => aeval_X ..

variable [WritAPI R.k] [MassAPI R.k]

lemma exists_spec [ChernAPI R.k] (z : c.Quill) : ∃ q, c.Spec z q := by
  have nil : ∀ i, c.panels ⟨c.i,.inr i⟩ ^ (c.profile.dim i + 1) = 0 := by
    intro i
    change c.panels (c.idx (.inr i)) ^ _ = _
    unfold panels
    rw [Equiv.symm_apply_apply]
    exact MassAPI.cast_nil ..
  obtain ⟨B,w⟩ := (c.trim z).has_writ c.idx
  obtain ⟨q,tint,eq⟩ := c.exists_blend c.panels nil (B.horizontal_homog w.homog)
  exact ⟨q, tint, by rw [eq,c.panels_normal]; exact w.graph⟩

/-- Retaining the exceptional-divisor identity while normalizing the graph expansion. -/
lemma Spec.exists_writ [CourtAPI] [FlatAPI R.k]
    {c : S.Center} {z : c.Quill} {q : c.Ink} (h : c.Spec z q) :
    ∃ B, (c.trim z).Writ c.idx B ∧ B.normal (X (R := ℚ)) 0 = c.blended q := by
  obtain ⟨B,w⟩ := (c.trim z).has_writ c.idx
  have eq : aeval c.panels (B.normal (X (R := ℚ)) 0) = aeval c.panels (c.blended q) := by
    rw [c.panels_normal]
    exact h.cancel w.graph
  refine ⟨B.retune (c.blended q), ⟨B.retune_homog _ w.homog h.tint.homogeneous,
    B.retune_monic _ w.homog h.tint.homogeneous z.gap_pos w.monic, ?_, ?_⟩,
    B.retune_horizontal _⟩
  · change (flatOp _).thenAs ((B.retune _).normal c.panels 0) _ = _
    rw [B.retune_normal,eq,sub_add_cancel]
    exact w.graph
  · intro Q m cuts
    let j := A.pull (Grass.π Q 1)
    have eq' : aeval (j ∘ c.panels) (B.normal (X (R := ℚ)) 0) =
        aeval (j ∘ c.panels) (c.blended q) := by
      simpa only [comp_aeval_apply, Function.comp_def] using congrArg j eq
    change (B.retune _).normal (j ∘ c.panels) _ = _
    rw [B.retune_normal,eq',sub_add_cancel]
    exact w.blow m cuts

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
