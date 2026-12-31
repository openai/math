module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mild
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.GaussianClip

/-!
# Mildness of entropy flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {S : ∀ [Tick], Static} {C : ∀ [Tick], Climate S}
  {A B : ∀ [Tick], Alphabet}
  (h : Often C.Valid)
include h

lemma mild_embed {x : ∀ [Tick], EN.State C.G A} (hx : Tame (C.embed x)) :
    Mild (C.embed x) where
  tame := hx
  approx {r} hr := by
    refine ⟨(C.embed x).clip (-r) r, hazy_iff.mpr ?_, ?_⟩
    · have m := (limited_std Climate.clipConst).moderate.mul ((tame_iff.mp hx).pow 2)
      refine (m.mul_negligible hr.invNegl).mono (leO_of_abs_le ?_)
      pulse [h,hr.pos] with h p
      rw [abs_of_nonneg dist_nonneg,← div_eq_mul_inv]
      exact (h.clip_embed x p).trans (le_abs_self _)
    · pulse [hr.pos] with p
      exact Score.inRange_clip _ (by linarith)

variable (p : ∀ [Tick], Port A B) {t : ∀ [Tick], ℝ}

lemma power_tag : dot (C.tag p t) (C.tag p t) = ink (t^2 * Real.log (Nat.card A)) := by
  apply ink_congr; pulse [h] with h; rw [h.pairing_tag,pow_two]

lemma mild_tag (m : Moderate base (glim (t^2 * Real.log (Nat.card A)))) :
    Mild (C.tag p t) := by
  have tame : Tame (C.tag p t) := by rw [tame_dot,power_tag h p,moderate_ink]; exact m
  have e : Hazy (C.embed (EN.readLine C.G p.piece t)) (C.tag p t) := by
    apply hazy_of_eq; pulse [h] with h; rw [h.tag_eq]
  exact (mild_embed h (e.tame tame)).congr e

lemma opp_tag (m : Moderate base (glim (t^2 * Real.log (Nat.card A)))) :
    Opp (C.tag p t) (C.tag p (-t)) := by
  have mn : Moderate base (glim ((-t)^2 * Real.log (Nat.card A))) := by
    simp only [neg_sq]; exact m
  refine ⟨(mild_tag h p m).tame,(mild_tag h p mn).tame,hazy_of_eq ?_⟩
  pulse [h] with h; rw [← h.tag_add,add_neg_cancel,h.tag_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
