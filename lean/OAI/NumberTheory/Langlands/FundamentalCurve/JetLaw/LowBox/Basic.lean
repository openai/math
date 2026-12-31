module
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Patch

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Feature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Age
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Restriction to basic high feature
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}


namespace LowBox

open CategoryTheory.Langlands

variable (e : LowBox L) (l : t.Label G) (s : Sample P G) (w : ℝ)

/-- Unmasked high feature, for test at z. -/
def basic (z : TimeGroup G) : Input A G → (A.tensor (t.S e.B w)).Cut
  | .jet Y => Jet.slotJet l s e.B w A Y
  | .fixed X => (tRight (t.S e.B w).gen).sub X
  | .step g => (t.amplify A).ageGeneric e.B w (min (g z - e.h) e.B.age)

variable [Ambient R] (ht : t.Valid) (hl : l.Valid)
    (gen : Jet.GenericLaws l s) (z : TimeGroup G)
variable {f : Profile G} (fit : (.slot e.B : Jet.Port L).Fits w f)

include ht hl gen fit

theorem le_basic_sup (x : Input A G) (ok : x.OK s)
    (near : ∀ y, 0 < f y → x.val z - e.h ≤ x.val y) :
    feature l s (.slot e.B) w f x ≤
      basic e l s w z x ⊔ (Jet.Port.slot e.B).D l w f A := by
  cases x with
  | fixed => exact le_rfl
  | jet Y =>
    have fit' : (Jet.Port.slot e.B).Fits w (G := G) e.B.profile := le_rfl (a := e.B.profile)
    exact ((gen.lift fit').restrict ok fit).ge
  | step g =>
    let age := min (g z - e.h) e.B.age
    change (tLeft A.gen).sub (l.slotK e.B w (f ⊓ g)) ≤
      (t.amplify A).ageGeneric e.B w age ⊔ (tLeft A.gen).sub (l.slotK e.B w f)
    by_cases h : 0 < age
    swap
    · rw [Tape.ageGeneric, dite_eq_right h, top_sup_eq]; exact le_top

    let C : Box L := ⟨e.B.band, min age e.B.age, lt_min h e.B.pos⟩
    have cb : C ≤ e.B := ⟨le_rfl,min_le_right ..⟩
    have fg : C.profile ⊓ f ≤ f ⊓ g := by
      apply le_inf inf_le_right
      intro y
      change min (C.profile y) (f y) ≤ g y
      rcases le_or_gt (f y) 0 with hy|hy
      · exact min_le_of_right_le (hy.trans (g.nonneg_apply y))
      rw [C.profile_apply]
      split
      · exact min_le_of_left_le ((min_le_left ..).trans ((min_le_left ..).trans (near y hy)))
      · exact min_le_of_left_le (g.nonneg_apply y)
    have a := gen.packet.anti fit.valid fg
    change l.slotK e.B w _ ≤ l.slotK e.B w _ at a
    rw [(hl.slot_laws ht e.B w).inf C.profile, hl.slot_profile ht w cb] at a
    rw [Tape.ageGeneric, dite_eq_left h, Tape.resG_amplify]
    have m := tLeft_exact A.gen
    apply le_trans ((tLeft A.gen).sub_mono a)
    rw [m.sub_sup, m.sub_ker]
    exact le_rfl

end LowBox

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
