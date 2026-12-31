module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Spectator transitions

Carry a window cut through an arrow with a spectator. Commutes
with vertical shifts, and with stacking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands

open scoped Ac

section

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    {X E Y : FB C}

/-- Thread through spectator. -/
def beam (f : Mor (X ⊗ₒ E) Y) {d} (a : Sb (win d X)) : Sb (win d Y) :=
  ((win d).map f).push (a.tensor (⊤ : Sb (win d E)))

variable {d e : ℝ} (f : Mor (X ⊗ₒ E) Y)

lemma beam_down (h : d ≤ e) (a : Sb (win e X)) :
    beam f ((down X h).push a) = (down Y h).push (beam f a) := by
  unfold beam
  rw [← Mor.seq_push, ← down_nat, Mor.seq_push]
  refine congrArg _ ?_
  exact ((Sb.push_tensor (down X h) (down E h) a ⊤).trans (by
    rw [Mor.push_top, (epic_down E h).range])).symm

lemma beam_tau (t : ℝ) (a : Sb (win d X)) :
    beam f ((tau t _).push a) = (tau t _).push (beam f a) := by
  unfold beam
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push]
  refine congrArg _ ?_
  change _ = (tau _ (_ ⊗ₒ _)).push _
  rw [tau_tensor_right, Sb.push_tensor, Mor.aid_push]

lemma beam_up (h : d ≤ e) (a : Sb (win d X)) :
    beam f ((up X h).push a) = (up Y h).push (beam f a) := by
  rw [← (epic_down X h).push_pull a, beam_down, ← Mor.seq_push, ← Mor.seq_push,
    down_up, down_up, beam_tau]

lemma beam_beam {F Z : FB C} (g : Mor (Y ⊗ₒ F) Z) (a : Sb (win d X)) :
    beam g (beam f a) = beam ((tAssoc ..).inv ≫ₐ f ▷ₐ F ≫ₐ g) a := by
  simp only [beam, AF.map_seq, Mor.seq_push]
  refine congrArg _ ?_
  rw [show (win d).map (f ▷ₐ F) = (win d).map f ▷ₐ (win d F) from rfl]
  have k :
      ((win d).map (tAssoc X E F).inv).push (a.tensor (⊤ : Sb (win d (E ⊗ₒ F)))) =
        (a.tensor (⊤ : Sb (win d E))).tensor (⊤ : Sb (win d F)) := by
    change (tAssoc (win d X) (win d E) (win d F)).inv.push _ = _
    apply Function.LeftInverse.injective (tAssoc ..).hom_monic.pull_push
    rw [← Mor.seq_push, Sb.assoc_push_tensor,
      Sb.tensor_top (⊤ : Sb (win d E)), AF.sub_top]
    simp
  rw [k, Sb.push_tensor, Mor.aid_push]

end

open Mirror

namespace Tuner

variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {k : Clef g C} {B : g.N} {X : FB C} (x : Tuner k B X)

set_option backward.isDefEq.respectTransparency.types false in
lemma ramp_sp (s : Sb (win g.c.W X)) :
    (k.ramp B (x.sp s)).ofDual = beam x.e.inv s := by
  rw [sp, OrderIso.apply_symm_apply]
  rfl

lemma sp_back (t : ℝ) (s : Sb (win g.c.W X)) :
    x.sp ((tau t _).push s) = (tau t _).pull (x.sp s) := by
  suffices (k.ramp B (x.sp ((tau t _).push s))).ofDual =
      (k.ramp B ((tau t _).pull (x.sp s))).ofDual from (k.ramp B).injective this
  rw [k.back, ramp_sp, ramp_sp, beam_tau]

end Tuner
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
