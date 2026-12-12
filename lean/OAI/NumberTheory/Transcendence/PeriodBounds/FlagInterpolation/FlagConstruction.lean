module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ActiveCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices

/-!
# Flag recipe

Following Estimates L4c and *p-adic Schanuel*. Some equations explaining `Station.assignedFlags`.
E.g. outside this claim see also `SimultaneousAssignments` compatibility when
two slots coincide, and `Lights` for final band lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

namespace Station

variable [Digit] [Arena.Facts] {Ω : Type} {B : Batch Ω} {t : Therm}
  (S : Station B t) (ξ : Splits)
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Tape'" => Tape (UltraGerm B.U ℂ) I

def moved (d : Ω → I → ℝ) (X : Pack B.U I) (j : Fin 3) : Tape' :=
  push (gauge B.U d)⁻¹ (X.flag j)

variable (I)

structure AssignmentProperties : Prop where
  -- X inside
  inside {F : Fin 3 → Tape'} (hf : ∀ i, Fits S.N (F i)) : S.Inside (S.flame ξ F)
  -- Formula for any rounding
  state {d} {X : Pack B.U I}
      (hd : ComparableFrames S.K X.wt d) (hx : X.Valid S.N) :
    (S.assignedFlags ξ).state X = (S.flame ξ (moved d X)).wire (fun ω => scaleD (d ω))
  -- Before conjugating: bottom if all degrees bottom
  rest {w : I → ℤ} {d} (hd : ComparableFrames S.K w d) :
    S.face .plus (push (gauge B.U d)⁻¹ (std fun _ => -(S.N:ℤ))) = S.bottom I
  -- Moving-coordinate reach formula
  reach {F : Fin 3 → Tape'} (hf : ∀ i, Fits S.N (F i)) :
    S.reachHt (S.flame ξ F) = algebraMap ℝ _
      (t.width * (2 * (Fintype.card I * (S.N : ℝ) + ∑ i, S.slotCosts ξ i * ht (F i))))
  -- Wide resolution
  retains {M : ℕ} {w : I → ℤ} {d} (hd : ComparableFrames S.K w d) (hw : InScale M w)
      {H} (wide : Wide B S.N M H) :
    ((S.bottom I).wire (fun ω => scaleD (d ω))).Resolved
      ((S.top I).wire (fun ω => scaleD (d ω))) H
  -- Index zero
  zero {w : I → ℤ} {d} (hd : ComparableFrames S.K w d) :
    S.flame ξ (moved d (.one w (std 0))) = S.const I (0,0)
  -- Two-flag recipe at s
  two {F G : Tape'} (hf : Fits S.N F) (hg : Fits S.N G) :
    S.flash ξ ![F,G,G] =
      S.face .plus F ⊓ S.bulb I ξ.s ⊔ S.face .plus G ⊓ S.veil I ξ.s

end Station

class AssignmentConstruction : Prop extends Arena.Facts where
  fireplace [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Pitched P σ) {ξ}
    (g : Generic S.K S.N S.W ξ)
    (I : Type) [Fintype I] [DecidableEq I] : S.AssignmentProperties ξ I

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
