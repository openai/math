module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay

/-!
# Berths: the slots used to run sweeps, viewed in larger dials

Allows restricting the actions and coefficients used for
attachments (e.g. to the profile-bounded categories for vertical
sweeps). Gate tests still use the larger categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

structure Berth where
  slot : RatSlot
  dial : Dial
  enter : slot.Act ⥤ dial.C.Obj

def Berth.TruePrice (X : Berth) : Prop :=
  ∀ z, (X.slot.P z).Display (X.dial.price z) X.enter

namespace Berth

def tests (X : Berth) (z : ℍ) (R : Stand X.dial) : Tests X.slot := fun η f =>
  ∃ g : Gate X.dial, g.Fits z η ∧ g.Tiny R η ∧ f = g.fee ∘ X.enter.obj

/-- The port that sweep steps use. -/
def port (X : Berth) (z : ℍ) (R : Stand X.dial) : Port X.slot := (X.tests z R).port

variable {X Y : Berth} {R : Stand X.dial} {S : Stand Y.dial}
  {G : Grid} {z : ℍ} {n : ℕ} {k : ℤ} {e h : ℝ} {v : X.slot.Act}
  {φ : X.dial.C ⟶ Y.dial.C}

/-- On-track through a move or width enlargement. Requires dials
with price normalized with respect to widening (for this use). -/
lemma widen (H : OnTrack G (X.port z R) n k e h v)
    (d : X.dial.Shows Y.dial φ 1) (s : R.Sends S φ 1)
    {f : X.slot.Act ⥤ Y.slot.Act}
    (disp : ∀ w, (X.slot.P w).Display (Y.slot.P w) f)
    (agree : ∀ a, Nonempty (φ.obj (X.enter.obj a) ≅ Y.enter.obj (f.obj a))) :
    OnTrack G (Y.port z S) n k e h (f.obj v) := by
  apply H.map disp
  intro p
  refine Debit.map p (disp I) ?_
  intro η g hg
  rintro ⟨k, hk, h, rfl⟩
  refine ⟨_, ⟨k.pull φ 1, hk.pull (d z), h.pull s (d z).pos, rfl⟩, ?_⟩
  intro a
  simp only [Function.comp_apply, Gate.pull_fee (d z).pos, Gate.fee_iso (agree a).some,
    inv_one, one_mul, le_refl]

end Berth

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
