module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame
public import OAI.NumberTheory.Langlands.AF.AFTransport

import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.Panel.PanelBasic

/-!
# Assembly along a lane

On a realized line, caps become intersections with images of layout
blocks. Thus assemblies are given by mixing in the layout.

Safety follows from individual lane block conditions; fitness
corresponds to defect of the whole layout.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane

variable {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X S : GradeSys} {G : Type} {H : ℝ} {M : Signals Ω X} {B : Shares}
variable {P : Panel Ω C D} {o : C}

private theorem rk_sub (P : Panel Ω C D) (A : Sb o) : rk (P.J.sub A) = rk A :=
  (P.scales_J.sb_mul _).trans (one_mul _)

variable {L : Lens X S G H} {w : PosReal}
variable {V : View P M L w o} {m : Line G H B} {T : Layout o B}
variable (h : V.Lane m T) (ho : 0 < len C o)

include h ho

theorem safe : L.Safe m w := by
  intro j
  apply mul_left_cancel₀ ho.ne'
  rw [← V.scale, ← RankHom.rk_apply, h.spot, rk_sub, h.image, V.scale]

theorem show_mark {f : Mor T.obj o} (hf : T.pack = f.asRel) (j : B) (x) :
    V.showCut ((L.patch m).mark j w x) =
      (P.J.map f).push ((P.J.map f).pull (V.showCut (L.plain.copy w x)) ⊓
        (P.J.splitMap T.split).block j) := by
  change V.showCut ((L.pad (m.mark j)).slot w ⊓ _) = _
  rw [map_inf, (h.safe ho).slot, h.spot, hf, RelA.asRel_push,
    P.exactJ.sub_push, P.exactJ.sub_block, ← Mor.push_inf_pull, inf_comm]

theorem show_assemble {f : Mor T.obj o} (hf : T.pack = f.asRel)
    (x : B.Power (X.win w)) :
    V.showCut ((L.patch m).assemble w x) =
      (P.J.map f).push ((P.J.splitMap T.split).mix fun j =>
        (P.J.map f).pull (V.showCut (L.plain.copy w (x j).val))) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [GradeSys.Patch.assemble, ← Finset.sup_univ_eq_iSup, map_finset_sup, Finset.sup_le_iff,
    Mor.push_le_iff, Split.mix_le_iff]
  simp only [Finset.mem_univ, forall_true_left, Function.comp_apply,
    h.show_mark ho hf, Mor.push_le_iff]

theorem miss :
    len C o * (L.patch m).miss w = len C o - (len C).sb T.pack.range := by
  obtain ⟨f, hf⟩ := h.graph
  have he : V.showCut ((L.patch m).assemble w ⊤) = P.J.sub T.pack.range := by
    rw [h.show_assemble ho hf]
    change (P.J.map f).push ((P.J.splitMap T.split).mix fun _ =>
      (P.J.map f).pull (V.showCut (L.plain.copy w ⊤))) = _
    rw [hf, RelA.range_asRel, P.exactJ.sub_range]
    simp
  rw [GradeSys.Patch.miss, L.target_mass, mul_sub, mul_one]
  congr 1
  rw [← V.scale, ← RankHom.rk_apply, he, rk_sub]
  rfl

omit ho in
theorem len_pack : len C T.obj = len C o * B.total := by
  rw [Shares.total, Finset.mul_sum, T.split.len_eq]
  exact Finset.sum_congr rfl (fun j _ => h.block j)

theorem defect :
    T.defect (len C) = len C o * (2 * (L.patch m).miss w + (B.total - 1)) := by
  obtain ⟨f, hf⟩ := h.graph
  have hz : T.pack.mulVal = ⊥ := by simp [hf]
  rw [Layout.defect, RelA.defect, RelA.rank, h.len_pack, hz, Length.sb_bot,
    mul_add, mul_left_comm _ 2, h.miss ho]
  ring

theorem miss_le_defect :
    len C o * (L.patch m).miss w ≤ T.defect (len C) := by
  obtain ⟨f, hf⟩ := h.graph
  rw [h.miss ho, Layout.defect, RelA.defect, RelA.rank,
    hf, RelA.range_asRel, RelA.mulVal_asRel, Length.sb_bot]
  have hr : (len C).sb f.range ≤ len C T.obj := (len C).rk_le_src _
  linarith only [hr]

theorem fit {ε : ℝ} (hd : T.defect (len C) ≤ len C o * ε) : L.Fit m w ε :=
  ⟨h.safe ho, le_of_mul_le_mul_left (h.miss_le_defect ho |>.trans hd) ho⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane
