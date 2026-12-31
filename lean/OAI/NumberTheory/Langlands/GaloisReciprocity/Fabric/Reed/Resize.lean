module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Dom
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Resizing score ranges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem mean_sum (X Y : Score2 L) : (X+Y).mean = X.mean + Y.mean :=
  Score.mean_add X.l2.l1 Y.l2.l1

private theorem shift_eq (X : Score2 L) (t : ℝ) :
    X.addConst t = X + Score2.constant t :=
  Score2.toScore_injective (Score.addConst_eq_add ..)

def resize (m M : ℝ) (X : Score2 L) : Score2 L :=
  (X.scale (2*M/m)).addConst (-M)

variable {m M : ℝ} (h : 0 < m) (k : 0 ≤ M) (X : Score2 L)
include h k

theorem resize_range (hx : X.InRange 0 m) :
    (resize m M X).InRange (-M) M := by
  have g := (hx.scale (by positivity : 0 ≤ 2*M/m)).addConst (-M)
  rw [mul_zero,zero_add,div_mul_cancel₀ _ h.ne',show 2*M + -M = M by ring] at g
  exact g

theorem resize_mean :
    (resize m M X).mean = 2*M/m * X.mean + rk (⊤ : L) * -M := by
  rw [resize, shift_eq,mean_sum, Score2.toScore_scale,Score.mean_scale _ (by positivity)]
  exact congrArg (_ + ·) (Score.mean_constant _)

theorem resize_eq :
    resize m M X = (X.scale m⁻¹).scale (2*M) + Score2.constant (-M) := by
  rw [resize,shift_eq,div_eq_mul_inv]
  exact congrArg (· + _) (Score2.toScore_injective
    (Score.scale_scale _ (by positivity) (by positivity)).symm)

theorem resize_cut (hx : X.InRange 0 m) (t : ℝ) :
    ∃ u, (resize m M X).ge t = X.ge u := by
  rw [resize,Score2.toScore_addConst,Score2.toScore_scale,Score.ge_addConst]
  rcases (by positivity : 0 ≤ 2*M/m).eq_or_lt with e|e
  · rw [← e,Score.scale_zero]
    change ∃ u, (if t - -M ≤ 0 then ⊤ else ⊥) = X.ge u
    split
    · exact ⟨_,(hx.ge_eq_top le_rfl).symm⟩
    · obtain ⟨u,hu⟩ := exists_gt m
      exact ⟨_,(hx.ge_eq_bot hu).symm⟩
  exact ⟨_,Score.ge_scale _ e _⟩

variable {X}

theorem Dom.resize {K : Type*} [CompleteLattice K] [Ranked K] [CutOK K]
    {f : L → K} {Y : Score2 K} (d : Dom f X Y) (hb : f ⊥ = ⊥) :
    Dom f (resize m M X) (resize m M Y) :=
  (d.scale hb (by positivity : 0 ≤ 2*M/m)).addConst (-M)

theorem Fixes.resize {e : L ≃o L} (d : Fixes e X) :
    Fixes e (resize m M X) :=
  (d.scale (by positivity : 0 ≤ 2*M/m)).addConst (-M)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
