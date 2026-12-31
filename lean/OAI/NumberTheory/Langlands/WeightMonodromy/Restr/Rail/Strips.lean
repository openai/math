module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Vertical
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Strips of one slab
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail
open Jordan.Arena BiproData
open scoped Ac
variable {A : Type} [Fintype A] (r : Rail A)
variable {V G : Type} {W : World V A G} {v : V} {n : ℝ}
variable {C : Ac} [Abel C] [Measured C] {p : PlaceDiagram C A G}
    (basic : p.Basic W v n) (I : Zone)
include basic

/-- Basket for CRT by strips. -/
def basket : On (fun i => I.atW (p.slab (r.strip i))) (I.atW (p.slab r.big)) :=
  On.ofIso (r.isIso_slab basic I.le).iso

theorem proj (i) : (r.basket basic I).proj i = (p.shrink r.big (r.strip i)).seg I.lo I.hi :=
  bipro.lift_proj _ _


theorem prefix_kernel (i : Fin r.N) :
    (r.basket basic I).split.part (Set.Iic i) =
      ((p.shrink r.big (r.rest (i.val+1))).seg I.lo I.hi).ker := by
  ext
  rw [On.mem_part_split, Mor.mem_ker, r.slab_ker basic I.le _ i.isLt]
  simp only [Set.mem_Iic, not_le, proj]
  rfl

private theorem ch_incl (J : Zone) (i : Fin r.N) (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) :
    (r.basket basic I).incl i ≫ₐ (p.slab r.big).ch I.lo I.hi J.lo J.hi =
      (p.slab (r.strip i)).ch I.lo I.hi J.lo J.hi ≫ₐ (r.basket basic J).incl i := by
  apply (r.basket basic J).ext_in
  intro j
  rw [Mor.seq_assoc, Mor.seq_assoc, proj,
    (p.shrink r.big (r.strip j)).seg_nat lo hi,
    ← r.proj basic I, ← r.proj basic J, ← Mor.seq_assoc]
  by_cases e : i = j
  · subst j; rw [On.diag, On.diag, Mor.aid_seq, Mor.seq_aid]
  · rw [On.off _ e, On.off _ e, Mor.zero_seq, Mor.seq_zero]

theorem natural {I J : Zone} (sub : J.Sub I) (i) :
    (I.cut J (p.slab (r.strip i))).Maps (I.cut J (p.slab r.big))
      ((r.basket basic I).incl i) ((r.basket basic J).incl i) := by
  simp only [Zone.cut, RelA.Maps, RelA.seq_rel, RelA.flip_rel, RelA.asRel_rel]
  rintro _ _ ⟨z, rfl, rfl⟩
  let K : Zone := ⟨I.lo, J.hi, sub.1.trans J.le⟩
  refine ⟨(r.basket basic K).incl i z, ?_, ?_⟩
  · rw [← Mor.seq_apply, r.ch_incl basic K I i le_rfl sub.2, Mor.seq_apply]
  · rw [← Mor.seq_apply, r.ch_incl basic K J i sub.1 le_rfl, Mor.seq_apply]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail

