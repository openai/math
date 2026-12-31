module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterOffice

/-!
# Pulse and switches

One-dimensional motion of a unit. The underlying column either goes
to a word or is a scalar (word empty).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I}

/-- A column to a word. -/
abbrev Pulse (M : Machine I) (Y : I → Tokens) :=
  ∀ i, M.Mask i → EntryCoin M i (Y i)

namespace Pulse
variable {Y : I → Tokens} (g : Pulse M Y)

/-- As a carrier. -/
def car (i) (j : M.Mask i) :
    Car (M.R i) (M.bench i).A (deg (Y i)) (tUnit _) (tUnit _) :=
  Car.mk (g i j ≫ₐ (M.bench i).F.map (tLUnit _).inv)

/-- As a shot. -/
def shot : Shot M (.text M Y) :=
  fun i j => fun _ _ => (car g i j).regrade (sub_zero _).symm

/-- As a 1-motion. -/
def motion : Motion M 1 := fun i => {
  ped := tUnit _
  gain := fun v => if v 0 then deg (Y i) else 0
  act := fun j v w _ =>
    if h : v 0 = w 0 then
      (Car.pure _ _ (aid _)).regrade (by rw [h, sub_self])
    else if hw : w 0 = true then
      (car g i j).regrade (by rw [hw] at h; simp [hw, h])
    else 0 }

def coin (v : Viewer M) : Coins M Y := fun i => g i (v.mask i)

end Pulse

/-- A scalar gives pulses with trivial word. -/
def scalarPulse (a : ∀ i, M.Mask i → Coin (M.bench i) (tUnit _)) : Pulse M (fun _ => ∅) :=
  fun i j => a i j ≫ₐ (M.bench i).F.map (M.book i).unit

variable {D : Type}

/-- Tag of a word. -/
structure WordTag (s : Station I) (Y : I → Tokens) (fee : Entry I D) : Prop where
  approaches : Approaches s.U s.F fee.year fee.width
  width : ∀ᶠ i in s.U.f, (Y i).width = fee.year i

/-- Orders authorizing a pulse. No requirements on tag, legality, etc.
Closed under eventual equality of the motion. -/
def Orders.Pulses (r : Orders M D) (U : UFrame I) (fee : Entry I D)
    {Y} (g : Pulse M Y) :=
  ∀ q, (∀ᶠ i in U.f, q i = Pulse.motion g i) → r.motion fee q

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
