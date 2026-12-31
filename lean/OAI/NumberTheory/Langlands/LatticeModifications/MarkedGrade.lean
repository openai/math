module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim

/-! # Bounds for graded pieces -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : E ≃ E} {w : List (Step n E)}
  [ChowBM k] [Biv (Space k)]

variable (p k n E) in
class MarkGrade : Prop where
  vanish {σ : E ≃ E} {w : List (Step n E)} {a : ℕ} {i : ℤ} {x : Op (bounded p k σ w a).toPt} :
    x.HasDegree i → (-i < 0 ∨ wordDim w < -i) → x = 0

lemma MarkCH.grade_bot [Finite E] [MarkProper p k n E] [MarkGrade p k n E]
    [Good (Space.pt k)] [ProperCancel (Space k)] [ChowPointAPI k]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : J p k n σ →* Module.End ℂ W)
    {i : ℤ} (h : i < 0 ∨ wordDim w < i) :
    grade ρ w i = ⊥ := by
  refine bot_unique (grade_le_inject ρ ?_)
  intro a x m hx
  simp [MarkGrade.vanish hx (by simpa only [neg_neg])]

end OAI.NumberTheory.Langlands.LatticeModifications
