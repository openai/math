module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Trim

/-!
# Saturating stands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X Y : Dial}

/-- Stands may be enlarged to everything whose cost is witnessed by
all fitting gates tiny on the marked objects. Useful for
mass-bounded dévissage. -/
def Stand.expand (R : Stand X) : Stand X := fun v m =>
  ∀ ⦃z η⦄, 0 ≤ η → ∀ g : Gate X, g.Fits z η → g.Tiny R η →
    g.fee v ≤ η * m

namespace Stand

variable {R : Stand X} {S : Stand Y} {u v : X.C.Obj} {m n : ℝ}

lemma expanded (h : R v m) : R.expand v m :=
  fun _ _ _ _ _ t => t h

lemma expand_mono (h : R.expand u m) (i : u ≅ v) (l : m ≤ n) :
    R.expand v n := by
  intro _ _ e g f t
  rw [← Gate.fee_iso i]
  exact (h e g f t).trans (mul_le_mul_of_nonneg_left l e)

/-- Send to the saturated target, even if the comparison cost
is only bounded above. -/
lemma sends_expand {φ : X.C ⟶ Y.C} {s : ℝ} (d : X.Shows Y φ s)
    (p : R.Sends S.expand φ s) :
    R.expand.Sends S.expand φ s := by
  intro v m h
  refine ⟨_,⟨Iso.refl _⟩,?_⟩
  intro z η e g f t
  have ht : g.Tiny S.expand η := fun h => h e g f t
  have q := h e _ (f.pull (d z)) (ht.pull p (d z).pos)
  rwa [Gate.pull_fee (d z).pos, inv_mul_le_iff₀ (d z).pos, mul_left_comm] at q


lemma Sends.expand {φ : X.C ⟶ Y.C} {s : ℝ} (p : R.Sends S φ s)
    (d : X.Shows Y φ s) :
    R.expand.Sends S.expand φ s := by
  apply sends_expand d
  intro v m h
  obtain ⟨w,i,q⟩ := p h
  exact ⟨w,i,expanded q⟩

lemma Latches.expand
    {A B : X.C.Obj ⥤ X.C.Obj} {α : A ⟶ B}
    {z b r k η} (h : R.Latches α z b r k η) (e : 0 ≤ η) :
    R.expand.Latches α z b r k η :=
  h.force fun g f t _ _ h => h e g f t

end Stand

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
