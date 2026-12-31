module

public import OAI.NumberTheory.Langlands.Wires.ThroughDefs
public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Active wires

A running structure equips through matrices and window arrows on wires with the
active premonoidal structure and storage, scaling image lengths upon whiskering.

Under richness (more precisely: fullness of window reduction from through matrices),
the window operations are already forced from the through operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] [Tensor N]

/-- Active structure on through matrices and (free) window arrows. -/
structure Running (W : Wires N C) (S : Store) where
  /-- Through operation. -/
  active : Active W.wire
  /-- Through storage. -/
  stored : Stored S active
  /-- Window operation. -/
  activeAt (d : ℝ) : Active (W.eval d)
  /-- Window storage. -/
  storedAt (d : ℝ) : Stored S (activeAt d)
  coeff_wr {X Y : N} (f : W.Mat X Y) (Z : N) (d : ℝ) :
    W.coeff (active.wr f Z) d = (activeAt d).wr (W.coeff f d) Z
  coeff_move (m : S.Move) {X Y : N} (f : W.Mat X Y) (d : ℝ) :
    W.coeff (stored.move m f) d = (storedAt d).move m (W.coeff f d)
  rank_unit : W.rank (tUnit N) = 1
  rank_tensor (X Y : N) : W.rank (X ⊗ₒ Y) = W.rank X * W.rank Y
  rk_wr {d : ℝ} {X Y : N} (f : Mor (W.eval d X) (W.eval d Y)) (Z : N) :
    (len C).rk ((activeAt d).wr f Z) = (len C).rk f * W.rank Z

namespace Running

variable {W : Wires N C} {S : Store} (R : W.Running S)
variable {X Y U V E : N} {f : W.Mat X Y} {t : S.Region}

/-- Optional handles of rank one. -/
def HasHandles : Prop :=
  ∀ t : S.Region, S.Tiny t → ∃ E : N, W.rank E = 1 ∧
    ∃ s : W.Mat E E, R.stored.IsHandle t s

attribute [simp] coeff_wr coeff_move

@[simp]
theorem coeff_wl (X : N) (g : W.Mat U V) (d : ℝ) :
    W.coeff (R.active.wl X g) d = (R.activeAt d).wl X (W.coeff g d) := by
  simp only [Active.wl, coeff_seq, coeff_wire, coeff_wr]

@[simp]
theorem coeff_map (f : W.Mat X Y) (g : W.Mat U V) (d : ℝ) :
    W.coeff (R.active.map f g) d = (R.activeAt d).map (W.coeff f d) (W.coeff g d) := by
  simp only [Active.map, coeff_seq, coeff_wr, coeff_wl]

theorem supports_iff :
    R.stored.Supports t f ↔ ∀ d, (R.storedAt d).Supports t (W.coeff f d) := by
  constructor
  · intro hf d m n h
    rw [← coeff_move, ← coeff_move, hf h]
  · intro hf m n h
    apply W.coeff_ext
    intro d
    rw [coeff_move, coeff_move, hf d h]

theorem supports_coeff (hf : R.stored.Supports t f) (d : ℝ) :
    (R.storedAt d).Supports t (W.coeff f d) :=
  R.supports_iff.mp hf d

theorem isHandle_coeff {s : W.Mat E E} (hs : R.stored.IsHandle t s)
    (d : ℝ) (h : (W.win d).Full) :
    (R.storedAt d).IsHandle t (W.coeff s d) where
  supports := R.supports_coeff hs.supports d
  invol := by rw [← coeff_seq, hs.invol, coeff_aid]
  release {X Y} f := by
    obtain ⟨g, hg⟩ : ∃ g : W.Mat X Y, W.coeff g d = f :=
      @h (W.wire X) (W.wire Y) f
    rw [← hg, ← coeff_wr, ← coeff_wl, ← coeff_wl, ← coeff_seq, ← coeff_seq]
    exact R.supports_coeff (hs.release g) d

end Running
end OAI.NumberTheory.Langlands.Wires
