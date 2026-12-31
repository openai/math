module

public import OAI.NumberTheory.Langlands.Wires.ThroughBasic
public import OAI.NumberTheory.Langlands.Wires.Tau
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Reach
import Mathlib.Tactic.Abel

/-!
# Inclusion of bottom window

In the central setting, complementary to `down`; precomposing it by
the respective down-map yields scalar multiplication. Hence every
square between windows (of the same widths) respects down iff it
respects up.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] (W : Wires N C)
variable {t d e : ℝ}

theorem ker_for_up (h : t ≤ d) (X : N) :
    (W.down h X).ker = (tau (d-t) (W.eval d X)).ker := by
  rw [down_ker, tau_ker, W.D_eval]

/-- Inclusion. -/
def up (h : t ≤ d) (X : N) : Mor (W.eval t X) (W.eval d X) :=
  (W.down_epic h X).desc _ (W.ker_for_up h X).le

theorem down_up (h : t ≤ d) (X : N) :
    W.down h X ≫ₐ W.up h X = tau (d-t) _ :=
  Mor.Epic.seq_desc ..

theorem up_down (h : t ≤ d) (X : N) :
    W.up h X ≫ₐ W.down h X = tau (d-t) _ := by
  rw [← (W.down_epic h X).cancel, ← Mor.seq_assoc, down_up, tau_nat]

theorem up_range (h : t ≤ d) (X : N) :
    (W.up h X).range = K t (W.eval d X) := by
  rw [← (W.down_epic h X).range_seq, down_up, tau_range, W.K_eval]

theorem up_monic (h : t ≤ d) (X : N) : (W.up h X).Monic := by
  rw [Mor.monic_iff]
  intro y
  obtain ⟨x,rfl⟩ := W.down_epic h X y
  rw [← Mor.seq_apply, down_up, ← Mor.mem_ker, ← Mor.mem_ker, W.ker_for_up]
  exact id

@[simp]
theorem up_refl (d : ℝ) (X : N) : W.up (le_refl d) X = aid _ := by
  rw [← (W.down_epic (le_refl d) X).cancel, down_up, sub_self, tau_zero,
    Mor.seq_aid, down_refl]

theorem up_comp (h : t ≤ d) (k : d ≤ e) (X : N) :
    W.up h X ≫ₐ W.up k X = W.up (h.trans k) X := by
  rw [← (W.down_epic (h.trans k) X).cancel, down_up, ← W.down_seq k h X,
    Mor.seq_assoc, ← Mor.seq_assoc _ (W.up h X), down_up, ← Mor.seq_assoc,
    ← tau_nat, Mor.seq_assoc, down_up, ← tau_add (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  congr 1
  abel

variable {X Y : N}

theorem up_iff (h : t ≤ d) (f : Mor (W.eval d X) (W.eval d Y))
    (g : Mor (W.eval t X) (W.eval t Y)) :
    W.up h X ≫ₐ f = g ≫ₐ W.up h Y ↔ f ≫ₐ W.down h Y = W.down h X ≫ₐ g := by
  rw [← (W.down_epic h X).cancel, ← Mor.seq_assoc, down_up, tau_nat,
    ← down_up _ h, ← Mor.seq_assoc, ← Mor.seq_assoc, (W.up_monic h Y).cancel]

theorem up_res (h : t ≤ d) (f : Mor (W.eval d X) (W.eval d Y)) :
    W.up h X ≫ₐ f = W.res h f ≫ₐ W.up h Y :=
  (W.up_iff ..).mpr (W.down_res h f).symm

theorem up_coeff (f : W.Mat X Y) (h : t ≤ d) :
    W.up h X ≫ₐ W.coeff f d = W.coeff f t ≫ₐ W.up h Y :=
  (W.up_iff ..).mpr (W.coeff_down f h)

theorem up_map (f : Mor X Y) (h : t ≤ d) :
    W.up h X ≫ₐ (W.eval d).map f = (W.eval t).map f ≫ₐ W.up h Y :=
  W.up_coeff (W.wire.map f) h

/-- Quotient of a bottom window is a bottom window of the quotient. -/
theorem up_down_square {l : ℝ} (h : t ≤ d) (k : e ≤ d)
    (h' : l ≤ e) (k' : l ≤ t) (r : d - t = e - l) (X : N) :
    W.up h X ≫ₐ W.down k X = W.down k' X ≫ₐ W.up h' X := by
  rw [← (W.down_epic h X).cancel, ← Mor.seq_assoc, down_up, tau_nat, r,
    ← down_up _ h', ← Mor.seq_assoc, ← Mor.seq_assoc, down_seq, down_seq]

end OAI.NumberTheory.Langlands.Wires
