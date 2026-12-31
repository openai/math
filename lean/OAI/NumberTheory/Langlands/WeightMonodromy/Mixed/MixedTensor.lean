module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

/-!
# Semisimplifying a tensor-generated class
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mixed

open FRep

variable {k G : Type} [Field k] [Group G] {Z X Y : FRep k G}

lemma generated_ss : X.TensorGenerated Y → X.TensorGenerated Y.ss :=
  ss_preserves (fun e h =>
    ⟨h.sub e.embeds, h.isSubquotient e.isSubquotient_right⟩) TensorGenerated.prod

variable [CharZero k]

lemma generated_of_char (h : Z.TensorGenerated X) (e : X.char = Y.char) :
    Z.TensorGenerated Y.ss :=
  (generated_ss h).iso ((ss_iso_iff_char_eq ..).mpr e)

lemma generated_shift (h : Z.TensorGenerated X.ss) (i : X.TensorGenerated Y) :
    Z.TensorGenerated Y.ss := by
  induction i with
  | self => exact h
  | one => exact generated_ss .one
  | prod _ _ a b =>
    exact generated_of_char (a.prod b) (by rw [char_prod, char_prod, char_ss, char_ss])
  | tensor _ _ a b =>
    exact generated_of_char (a.tensor b) (by rw [char_tensor, char_tensor, char_ss, char_ss])
  | dual _ a =>
    exact generated_of_char a.dual (funext fun g => by rw [char_dual, char_dual, char_ss])
  | sub _ e a =>
    obtain ⟨_, s⟩ := e.exists_ses
    exact (a.iso s.ss).sub (ses_prod ..).embeds
