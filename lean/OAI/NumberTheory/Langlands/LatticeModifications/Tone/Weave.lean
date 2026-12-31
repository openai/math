module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Stamp
public import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.CategoryTheory.Langlands.TensorInterchange

/-!
# Weaving matched stamps

Any generic mask merge going into a rectangle works.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands
open Filter Mirror
open scoped Ac ENNReal


variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {k : Clef g C} {B D E : g.N} {X Y Z : FB C}

private lemma side (d : ℝ) (f : Mor Z (X ⊗ₒ Y)) (a b c)
    (h : ((win d).map f).push c ≤ Sb.tensor (X := win d X) (Y := win d Y) a b)
    (x : Sb (win d X)) (y : Sb (win d Y)) (leg : a = x ∨ b = y) :
    (prefArrow d f).staram.rel x y c := by
  rw [Mor.staram_rel, prefArrow, Mor.seq_pull, ← Mor.push_le_iff]
  refine h.trans ?_
  rw [Sb.fence, ← Mor.ker_seq, ← Mor.pull_bot, ← Mor.push_le_iff]
  rw [WindowTensor.winComp_nat (killed_win ..) (killed_win ..) _ _, Mor.seq_push,
      Sb.push_tensor]
  · have zero {W : C} (z : Sb W) : z.proj.push z = ⊥ := by
      rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
    rcases leg with rfl|rfl
    · rw [zero, Sb.bot_tensor, Mor.push_bot]
    · rw [zero, Sb.tensor_bot, Mor.push_bot]
  all_goals exact (killed_win ..).quot _


private lemma weave_tensor {H : Ac} [Abel H] [SemTensor H] [TensorRightExact H]
    {A B D E : H} (a : Sb A) (b : Sb B) (d : Sb D) (e : Sb E) :
    (tInterchange ..).hom.push ((a.tensor b).tensor (d.tensor e)) =
      (a.tensor d).tensor (b.tensor e) := by
  rw [← Sb.range_incl a, ← Sb.range_incl b, ← Sb.range_incl d, ← Sb.range_incl e]
  simp only [← Mor.range_tensor]
  rw [← Mor.range_seq, tInterchange_nat, Mor.range_seq, (tInterchange ..).hom_epic.range,
    Mor.push_top]


namespace Tuner

variable {x : Tuner k B X} {y : Tuner k D Y} {z : Tuner k E Z}
    {f : Mor (B ⊗ₒ D) E} {δ : Mor Z (X ⊗ₒ Y)} {φ : IsoA z.pad (x.pad ⊗ₒ y.pad)}

private lemma stretch (h : Matches x y z f δ φ)
    (d : ℝ) (a : Sb (win d X)) (b : Sb (win d Y)) (c : Sb (win d Z))
    (l : ((win d).map δ).push c ≤ a.tensor b) :
    ((win d).map (k.J.map f.op ≫ₐ (k.J.mul B.op D.op).inv)).push (beam z.e.inv c) ≤
      (beam x.e.inv a).tensor (beam y.e.inv b) := by
  unfold Matches at h
  unfold beam
  rw [h, ← Mor.seq_push, ← AF.map_seq]
  rw [← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  simp only [AF.map_seq, Mor.seq_push]
  change (((win d).map x.e.inv) ⊗ₐ (win d).map y.e.inv).push
    ((tInterchange ..).hom.push
      (((win d).map δ ⊗ₐ (win d).map φ.hom).push _)) ≤ _
  rw [← Sb.push_tensor, Sb.push_tensor ((win d).map δ), ← weave_tensor]
  refine Mor.push_mono _ (Mor.push_mono _ (Sb.tensor_mono l ?_))
  rw [Sb.tensor_top, AF.sub_top]
  exact le_top

lemma Matches.warp (h : Matches x y z f δ φ)
    (a : Sb (win g.c.W X)) (b : Sb (win g.c.W Y)) (c : Sb (win g.c.W Z))
    (l : ((win g.c.W).map δ).push c ≤ a.tensor b) (a' b')
    (leg : x.sp a = a' ∨ y.sp b = b') :
    g.c.Leads (g.g.rect a' b') f (z.sp c) := by
  rw [k.leads]
  have r := stretch h _ _ _ _ l
  rw [← ramp_sp, ← ramp_sp, ← ramp_sp] at r
  refine side _ _ _ _ _ r _ _ ?_
  rcases leg with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [LengthComplete C] [GenericKit.{0}] [Subsingleton (Eval C)]

lemma Matches.weaves (h : Matches x y z f δ φ)
    (m : Sb (gen C X) → Sb (gen C Y) → Sb (gen C Z))
    (into : ∀ s t, ((gen C).map δ).push (m s t) ≤ s.tensor t) :
    x.stamp.Weaves y.stamp z.stamp m f := by
  have r (s t) : ((win g.c.W).map δ).push (genRed _ (m s t)) ≤
      (genRed g.c.W s).tensor (genRed g.c.W t) := by
    rw [← genRed_tensor]
    exact (push_genRed_le ..).trans (genRed_mono _ (into s t))
  exact ⟨fun s t => h.warp _ _ _ (r s t) _ _ (.inl rfl),
    fun s t => h.warp _ _ _ (r s t) _ _ (.inr rfl)⟩

end Tuner
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
