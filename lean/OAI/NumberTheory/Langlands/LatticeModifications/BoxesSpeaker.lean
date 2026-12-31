module

public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
public import OAI.CategoryTheory.Langlands.TailTensorExact

/-!
# Speaker action on cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] (W : ℝ) (E : FB C)
  {X : C}

def speaker (W : ℝ) (E : FB C) (x : Sb X) : Sb (X ⊗ₒ win W E) :=
  x.tensor ⊤

omit [Measured C] [LocalCore C] [TailTensor C] in
lemma speaker_mono : Monotone (speaker W E (X := X)) :=
  fun _ _ h => Sb.tensor_mono h le_rfl

lemma speaker_sup (x y : Sb X) :
    speaker W E (x ⊔ y) = speaker W E x ⊔ speaker W E y :=
  Sb.sup_tensor ..

omit [Measured C] [LocalCore C] [TailTensor C] in
lemma speaker_top : speaker W E (⊤ : Sb X) = ⊤ := by
  rw [speaker, Sb.tensor_top, AF.sub_top]

omit [Measured C] [LocalCore C] [TailTensor C] in
lemma speaker_bot : speaker W E (⊥ : Sb X) = ⊥ := by
  rw [speaker, Sb.tensor_top, AF.sub_bot]

lemma speaker_push {Y : C} (f : Mor X Y) (x : Sb X) :
    speaker W E (f.push x) = (f ▷ₐ win W E).push (speaker W E x) := by
  rw [speaker, speaker, Sb.push_tensor, Mor.aid_push]

lemma speaker_tau (d : ℝ) (x : Sb X) :
    speaker W E ((tau d X).push x) = (tau d _).push (speaker W E x) := by
  rw [tau_tensor_right, speaker_push]

variable [Subsingleton (Eval C)] {W}

lemma rk_speaker (hx : Killed W X) (x : Sb X) :
    rk (speaker W E x) = rk x * len C (win 1 E) := by
  obtain ⟨e, he⟩ := Rates.scalar_eval (C := C)
  rw [speaker, Sb.tensor_top]
  change (len C).rk (x.incl ▷ₐ win W E) = len C x.obj * _
  rw [(len C).rk_monic (monic_tensor_win E hx x.incl_monic), ← he]
  exact evlen_tensor_win e (hx.monic x.incl_monic) E

lemma gap_speaker (hx : Killed W X) (x y : Sb X) :
    gap (speaker W E x) (speaker W E y) = gap x y * len C (win 1 E) := by
  rw [gap_eq, gap_eq, ← speaker_sup, rk_speaker E hx, rk_speaker E hx, sub_mul]

lemma speaker_inf (hx : Killed W X) (x y : Sb X) :
    speaker W E (x ⊓ y) = speaker W E x ⊓ speaker W E y := by
  have le : speaker W E (x ⊓ y) ≤ speaker W E x ⊓ speaker W E y := le_inf (speaker_mono W E inf_le_left)
    (speaker_mono W E inf_le_right)
  refine le_antisymm le (gap_nonpos.mp ?_)
  have e := gap_speaker E hx x y
  rw [gap, rk_speaker E hx, gap, sub_mul] at e
  rw [gap, inf_eq_right.mpr le, rk_speaker E hx, sub_right_inj.mp e, sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications
