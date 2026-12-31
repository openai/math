module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSpeaker
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stamp of a tuner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone
open Filter Mirror
open scoped Ac ENNReal


section

open Depths

variable {C D' : Ac} [Abel C] [Abel D'] [TauDepth C] [TauDepth D']
    [Measured C] [Measured D'] {X : C} {Y : D'}

private lemma k_gap (t : ℝ) :
    gap ⊤ (K t X) = gap (D t X) ⊥ := by
  simp [gap, Sb.rk_bot]
  rw [← tau_range, ← tau_ker]
  exact sub_eq_of_eq_add' ((len C).ker_add_rk _).symm

lemma stamp_depth (sp : Sb X → Sb Y)
    (lo : sp ⊥ = ⊤) (hi : sp ⊤ = ⊥)
    (t : ℝ)
    (shift : ∀ a, sp ((tau t X).push a) = (tau t Y).pull (sp a))
    (factor : ℝ)
    (fee : ∀ a b, gap (sp a) (sp b) = factor * gap b a) :
    sp (K t X) = D t Y := by
  have bound : D t Y ≤ sp (K t X) := by
    rw [← tau_range, ← Mor.push_top, Mor.push_le_iff, ← shift, ← tau_ker]
    rw [← Mor.pull_bot, Mor.push_pull, bot_inf_eq, lo]
  have eq : sp (D t X) = K t Y := by
    rw [← tau_range, ← Mor.push_top, shift, hi, Mor.pull_bot, tau_ker]
  have same : gap (sp (K t X)) ⊥ = gap (D t Y) ⊥ := by
    rw [← k_gap, ← eq, ← hi, ← lo, fee, fee, k_gap]
  simp [gap] at same
  apply le_antisymm _ bound
  rw [← gap_nonpos, gap, inf_of_le_right bound, same, sub_self]

end

namespace Tuner

open CategoryTheory.Langlands

variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {k : Clef g C} {B : g.N} {X : FB C} (x : Tuner k B X)

lemma ramp_sp_eq (s : Sb (win g.c.W X)) :
    (k.ramp B (x.sp s)).ofDual =
      ((win g.c.W).iso x.e).inv.push (s.tensor (⊤ : Sb (win g.c.W x.pad))) :=
  x.ramp_sp _

lemma sp_bot : x.sp ⊥ = ⊤ := by
  apply (k.ramp B).injective
  apply OrderDual.ofDual.injective
  rw [TopHomClass.map_top, ramp_sp_eq, Sb.tensor_top, AF.sub_bot, Mor.push_bot]
  rfl

lemma sp_top : x.sp ⊤ = ⊥ := by
  apply (k.ramp B).injective
  apply OrderDual.ofDual.injective
  rw [BotHomClass.map_bot, ramp_sp_eq, Sb.tensor_top, AF.sub_top,
    Mor.push_top, ((win _).iso x.e).inv_epic.range]
  rfl

variable [Subsingleton (Eval C)]

lemma gap_sp (s t : Sb (win g.c.W X)) :
    gap (x.sp s) (x.sp t) = len C (win 1 x.pad) * gap t s := by
  rw [← k.cost, ramp_sp_eq, ramp_sp_eq, Mor.gap_gc, ((win _).iso x.e).inv_monic.pull_push,
    mul_comm]
  exact gap_speaker _ (killed_win ..) t s

@[instance_reducible] def stamp : Epic.Stamp g B X where
  sp := x.sp
  factor := len C (win 1 x.pad)
  pos := x.pos
  gap_sp := x.gap_sp
  sp_ker t := stamp_depth _ x.sp_bot x.sp_top t (x.sp_back t) _ x.gap_sp

lemma shifts : x.stamp.Shifts := ⟨x.sp_back⟩

end Tuner
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
