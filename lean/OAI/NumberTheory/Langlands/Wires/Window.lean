module

public import OAI.NumberTheory.Langlands.Depths.Window
public import OAI.NumberTheory.Langlands.Wires.ThroughBasic
public import OAI.CategoryTheory.Langlands.GeneratorMap.ProjectiveCover
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Viewing wire windows within a fixed width

* `W.panel w`: wire windows width w.
* `W.pane h`: wire windows of width d ≤ w (`h`).
* `W.paneCoeff h f`: evaluation of a through matrix in that setting.
* `W.paneDown h k`: the map within a window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open CategoryTheory.Langlands

open scoped Ac
open Depths Win

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    (W : Wires N C) {w d : ℝ}


def pane (h : d ≤ w) : AF N (Win C w) :=
  lift (W.eval d) fun X ↦ (W.killed_eval d X).mono h

abbrev panel (w : ℝ) := W.pane (le_refl w)

variable (h : d ≤ w) {X Y Z : N}

theorem incl_pane (X : N) : incl (W.pane h X) = W.eval d X := rfl

theorem len_pane (X : N) :
    len _ (W.pane h X) = max d 0 * W.rank X := W.len_eval d X

def paneCoeff (f : W.Mat X Y) : Mor (W.pane h X) (W.pane h Y) :=
  liftMap (W.coeff f d)


theorem paneCoeff_aid (X : N) :
    W.paneCoeff h (aid (W.wire X)) = aid _ := rfl

theorem paneCoeff_seq (f : W.Mat X Y) (g : W.Mat Y Z) :
    W.paneCoeff h (f ≫ₐ g) = W.paneCoeff h f ≫ₐ W.paneCoeff h g := rfl

theorem paneCoeff_add (f g : W.Mat X Y) :
    W.paneCoeff h (f + g) = W.paneCoeff h f + W.paneCoeff h g := rfl

theorem paneCoeff_wire (f : Mor X Y) :
    W.paneCoeff h (W.wire.map f) = (W.pane h).map f := rfl

variable {e : ℝ}

def paneDown (k : e ≤ d) (X : N) :
    Mor (W.pane h X) (W.pane (k.trans h) X) :=
  liftMap (W.down k X)

theorem paneDown_refl (X : N) : W.paneDown h (le_refl d) X = aid _ :=
  W.down_refl d X

theorem paneDown_seq (k : e ≤ d) {c} (j : c ≤ e) (X : N) :
    W.paneDown h k X ≫ₐ W.paneDown _ j X = W.paneDown h (j.trans k) X :=
  W.down_seq k j X

theorem paneDown_epic (k : e ≤ d) (X : N) : (W.paneDown h k X).Epic :=
  W.down_epic k X

theorem paneCoeff_down (k : e ≤ d) (f : W.Mat X Y) :
    W.paneCoeff h f ≫ₐ W.paneDown h k Y =
    W.paneDown h k X ≫ₐ W.paneCoeff _ f :=
  W.coeff_down f k


variable [W.Rich]

theorem paneCoeff_surjective (f : Mor (W.pane h X) (W.pane h Y)) :
    ∃ g : W.Mat X Y, W.paneCoeff h g = f :=
  W.lift f

theorem panel_covers (w : ℝ) : EpiGenerates (W.panel w).obj := by
  intro X
  obtain ⟨Y, f, hf⟩ := W.cover_at (killed X)
  exact ⟨Y, liftMap f, hf⟩

theorem panel_projective (w : ℝ) :
    GeneratorMap.ProjectiveFamily (W.panel w).obj := by
  intro X Y Z f p hp
  exact W.projective (X := X) (killed Y) (p := incl.map p) hp (incl.map f)

theorem pane_cover (X : N) {Y : Win C w} (hk : Killed d (incl Y))
    (hr : (len C).profile (incl Y) 0 ≤ W.rank X) :
    ∃ f : Mor (W.pane h X) Y, f.Epic :=
  W.cover_sharp X hk hr

theorem panel_cover (X : N) {Y : Win C w}
    (hr : (len C).profile (incl Y) 0 ≤ W.rank X) :
    ∃ f : Mor (W.panel w X) Y, f.Epic :=
  W.pane_cover _ X (killed Y) hr

end OAI.NumberTheory.Langlands.Wires
