module

public import OAI.NumberTheory.Langlands.CenteredOp
public import OAI.NumberTheory.Langlands.WD.ClebschGordan

/-!
# Clebsch–Gordan for centered strings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {W : Type}
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable (X Y : FRep ℂ W) (hx : X.OpenKer) (hy : Y.OpenKer) (m n : ℕ)

theorem tensor_centered_centered :
    ((centered X hx m).tensor (centered Y hy n)).Iso
      (pi fun a : Fin (min m n + 1) =>
        centered (X.tensor Y) (hx.tensor hy) (m + n - 2 * a.val)) := by
  unfold centered
  refine (tensor_string_string ..).trans (Iso.pi fun a => FRep.Iso.string _ _ _ ?_)
  rw [FRep.tensor_normTwist_normTwist, ← FRep.normTwist_intCast,
    FRep.normTwist_normTwist, Nat.cast_sub (by omega : 2 * a.val ≤ m + n)]
  push_cast
  ring_nf
  rfl

end OAI.NumberTheory.Langlands.WD
