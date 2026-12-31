module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Tensor degree defect
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X Y Z : R.C}

def defect (X Y : R.C) :=
  R.deg (X ⊗ₒ Y) - (R.deg X * R.rk Y + R.rk X * R.deg Y)

theorem defect_symm (X Y : R.C) : defect X Y = defect Y X := by
  rw [defect,defect, R.deg_iso (tBraid X Y)]
  ring

theorem defect_bundle (X Y : R.C) [IsBundle X] : defect X Y = 0 := by
  rw [defect, R.deg_tensor]; ring

private lemma deg_short {f : Mor X Y} {g : Mor Y Z} (he : ExactA f g)
    (hg : g.Epic) (h : R.rk Y = R.rk X + R.rk Z) :
    R.deg Y ≤ R.deg X + R.deg Z := by
  have h' : ShortExactA f.range.incl g :=
    ⟨f.range.incl_monic, ExactA.iff_range.mpr (by rw [Sb.range_incl, he.range]), hg⟩
  have : IsTorsion f.ker.obj := R.rk_eq_zero.mp (by
    linarith only [R.rk_exact h', R.rk_exact f.short_factor, h])
  linarith only [R.deg_exact h', R.deg_exact f.short_factor, R.deg_nonneg f.ker.obj]

theorem defect_short {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (T : R.C) :
    defect Y T ≤ defect X T + defect Z T := by
  unfold defect
  rw [R.deg_exact h, R.rk_exact h]
  have hd : R.deg (Y ⊗ₒ T) ≤ R.deg (X ⊗ₒ T) + R.deg (Z ⊗ₒ T) := by
    obtain ⟨he,hg⟩ := R.rightExact_right T h.exact h.epic
    apply deg_short he hg
    change R.rk (_ ⊗ₒ _) = R.rk (_ ⊗ₒ _) + R.rk (_ ⊗ₒ _)
    rw [R.rk_tensor,R.rk_tensor,R.rk_tensor,R.rk_exact h,add_mul]
  linarith only [hd]

/-- Passing to a smaller subobject with bundle difference
can only decrease tensor defect of the quotient. -/
theorem defect_peel (G : Sb X) (p : Sb G.obj) (hp : IsBundle p.quot) (Y : R.C) :
    defect (G.incl.push p).quot Y ≤ defect G.quot Y := by
  let q := G.incl.push p
  have hq : q ≤ G := (G.incl.push_le_range p).trans G.range_incl.le
  have hs : G.incl.Sends p q := Mor.sends_iff_push.mpr le_rfl
  have hi : hs.onQuot.Monic := by
    apply Mor.monic_iff_ker.mpr
    apply p.proj_epic.pull_injective
    rw [← Mor.ker_seq, hs.proj_onQuot, Mor.ker_seq, q.ker_proj,
      Mor.pull_bot, p.ker_proj]
    exact G.incl_monic.pull_push p
  have he : ExactA hs.onQuot (Sb.quotOfLE hq) := by
    apply ExactA.iff_range.mpr
    rw [← p.proj_epic.range_seq, hs.proj_onQuot, Mor.range_seq, G.range_incl,
      ← q.proj_epic.push_pull (Sb.quotOfLE hq).ker, ← Mor.ker_seq, Sb.proj_quotOfLE, G.ker_proj]
  exact (defect_short ⟨hi, he, Sb.quotOfLE_epic hq⟩ Y).trans
    (by rw [defect_bundle p.quot, zero_add])

theorem defect_torsion (X Y : R.C) [IsTorsion X] [IsTorsion Y] :
    defect X Y ≤ 0 ↔ IsZeroA (X ⊗ₒ Y) := by
  rw [defect, IsTorsion.rk_eq X, IsTorsion.rk_eq Y, mul_zero, zero_mul, add_zero,
    sub_zero, ← R.deg_eq_zero]
  exact ⟨fun h => le_antisymm h (R.deg_nonneg _), Eq.le⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation
