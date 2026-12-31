module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Poster
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Outrun
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-! Transmit and receive gates for moving an emitting state. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open EN Lab

namespace Cross

variable {K : LabelKit} (Y : ALab K)

/-- Add the negative first letter to the second. -/
def send : Gate (Y.lab.prod Y.lab) (Y.lab.prod Y.lab) :=
  (shear Y (.id _)).symm

/-- Add the negative second letter to the first. -/
def recv : Gate (Y.lab.prod Y.lab) (Y.lab.prod Y.lab) :=
  (Gate.swap _ _).trans ((send Y).trans (.swap _ _))

private theorem gate_eq :
    recv Y =
      ((Gate.refl _).prod (negGate Y)).trans
        ((shear Y (.id _)).trans ((Gate.swap _ _).trans (send Y))) := by
  ext ⟨x,y⟩
  simp [recv, send]
  rw [sub_eq_add_neg, add_comm]

variable {G : Geo K}

/-- Transposing the emission into the empty register. -/
theorem mix {p : State G Y.lab} (h : Emits Y p 0) :
    push (send Y) (0 ⊗ₑ p) = push (recv Y) (p ⊗ₑ 0) := by
  unfold Emits Emit at h
  rw [gate_eq, push_trans, push_prod, push_refl, push_zero, push_trans, h,
    push_trans, push_swap]

theorem recv_fix {p q : State G Y.lab} (h : Emits Y q p) :
    push (recv Y) (p ⊗ₑ q) = p ⊗ₑ q := by
  have hm : push (send Y) (q ⊗ₑ p) = q ⊗ₑ p :=
    push_injective (shear Y (.id _)) ((push_push_symm _ _).trans h.symm)
  rw [recv, push_trans, push_swap, push_trans, hm, push_swap]

variable (U : Lab K)

/-- Move the spectator out of the way. -/
def turn : Gate ((Y.lab.prod U).prod Y.lab) ((Y.lab.prod Y.lab).prod U) :=
  (Gate.assoc ..).trans
    (((Gate.refl _).prod (Gate.swap _ _)).trans (Gate.assoc ..).symm)

/-- Pad a two-letter gate, threading past the spectator. -/
def pad (g : Gate (Y.lab.prod Y.lab) (Y.lab.prod Y.lab)) :
    Gate ((Y.lab.prod U).prod Y.lab) ((Y.lab.prod U).prod Y.lab) :=
  (turn Y U).trans ((g.prod (.refl U)).trans (turn Y U).symm)

theorem turn_push (p q : State G Y.lab) (r : State G U) :
    push (turn Y U) ((p ⊗ₑ r) ⊗ₑ q) = (p ⊗ₑ q) ⊗ₑ r := by
  rw [turn, push_trans, push_assoc, push_trans, push_prod, push_refl, push_swap, push_assoc_symm]

private theorem pad_push (g : Gate (Y.lab.prod Y.lab) (Y.lab.prod Y.lab))
    (p q : State G Y.lab) :
    push (turn Y U) (push (pad Y U g) ((p ⊗ₑ 0) ⊗ₑ q)) = push g (p ⊗ₑ q) ⊗ₑ 0 := by
  rw [pad, push_trans, turn_push, push_trans, push_prod, push_zero, push_push_symm]

abbrev tx := pad Y U (send Y)

abbrev rx := pad Y U (recv Y)

theorem tx_fst (x : (Y.lab.prod U).prod Y.lab) : (tx Y U x).1 = x.1 := rfl

theorem tx_symm_fst (x : (Y.lab.prod U).prod Y.lab) : ((tx Y U).symm x).1 = x.1 := rfl

theorem meet {p : State G Y.lab} (h : Emits Y p 0) :
    push (tx Y U) (0 ⊗ₑ p) = push (rx Y U) ((p ⊗ₑ 0) ⊗ₑ 0) := by
  apply push_injective (turn Y U)
  rw [← zero_tens_zero, pad_push, pad_push, mix Y h]

theorem rx_fix {p q : State G Y.lab} (h : Emits Y q p) :
    push (rx Y U) ((p ⊗ₑ 0) ⊗ₑ q) = (p ⊗ₑ 0) ⊗ₑ q := by
  apply push_injective (turn Y U)
  rw [pad_push, recv_fix Y h, turn_push]

end Cross
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Shorter distance after receiving in the marker register. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN Lab

namespace Poster

open Langlands

variable {R : Arith} {T : LMS R.B} {r : Regs finiteKit.groupoid R}
  {G : Geo finiteKit}

/-- If an observation stays fixed under transmission into a
fresh hot register, moving the emitting signal from there to
the hot register on the left may only shorten distance. -/
theorem listen (P : Poster T r G)
    (X : Row R.B) (Y : ALab finiteKit) (U : Alphabet)
    (q : State G Y.lab) (send : Emits Y q 0)
    (empty : ∀ t, 0 ≤ t → Emits Y (anchor G Y.lab t) 0)
    (hot : ∃ t, 0 ≤ t ∧ Emits Y (anchor G Y.lab t) q)
    (z : T (X * r.row (Y.lab.prod U)))
    (fix : T.act (sleeve r X (Cross.tx Y U)) (tandem T r X z 0) = tandem T r X z 0) :
    dist z (P.post X (q ⊗ₑ 0)) ≤ dist (T.mul z 0) (T.mul 0 (P.showAt q)) := by
  obtain ⟨u, hu, pass⟩ := hot
  let h := fun t => P.showAt (anchor G Y.lab t)
  have zero : h 0 = 0 := by unfold h; rw [anchor_zero, P.zero]
  refine le_trans (receive (tandem T r X (B := Y.lab)) ?_ ?_
    (T.isometry_act (sleeve r X (Cross.tx Y U)))
    (T.isometry_act (sleeve r X (Cross.rx Y U))) z _ (P.showAt q) fix ?_
    h ?_ zero ?_ u hu ?_) ?_

  · intro y x x'
    simp [tandem]
  · intro x
    exact (T.isometry_act _).comp (T.isometry_mul_right x _)
  · have hm := congrArg (P.post X) (Cross.meet Y U send)
    rwa [P.post_gate, P.post_pair, P.post_zero, P.post_gate, P.post_pair, P.zero] at hm
  · intro t s _ hs le
    unfold h
    rw [← (P.iso _).interp, interp_anchor G _ _ _ hs le, mul_zero, zero_add]
  · intro t ht
    have ha := congrArg (P.post X) (Cross.rx_fix Y U (empty t ht))
    rwa [zero_tens_zero, P.post_gate, P.post_pair, P.post_zero] at ha
  · have ha := congrArg (P.post X) (Cross.rx_fix Y U pass)
    rwa [P.post_gate, P.post_pair] at ha
  · simp [tandem]

end Poster
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
