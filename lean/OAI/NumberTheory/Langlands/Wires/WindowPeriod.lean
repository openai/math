module

public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Period maps in windows
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths Win

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    (W : Wires N C) {w d : ℝ}


section
variable (h : d ≤ w) {X Y : N} {t : ℝ} {W} {f : W.Mat X Y}


theorem Period.pane_exact (hf : W.Period f t) (ht : t ≤ d) :
    ExactA (W.paneCoeff h f) (W.paneDown h ht Y) := by
  change ExactA (W.coeff f d) (W.down ht Y)
  rw [ExactA.iff_range, hf.range, W.down_ker]

theorem Period.pane_short (hf : W.Period f t) (ht : t ≤ d)
    {c : ℝ} (hc : c ≤ d) (he : d - t = c) :
    ∃ j : Mor (W.pane (hc.trans h) X) (W.pane h Y),
      W.paneDown h hc X ≫ₐ j = W.paneCoeff h f ∧
      ShortExactA j (W.paneDown h ht Y) := by
  have hk : (W.coeff f d).ker = (W.down hc X).ker := by
    rw [hf.ker, W.K_eval, W.down_ker, he]
  obtain ⟨j, hj⟩ := (W.down_epic hc X).exists_desc _ hk.ge
  have hjm : j.Monic := by
    apply Mor.monic_iff.mpr
    intro z hz
    obtain ⟨x, rfl⟩ := W.down_epic hc X z
    apply hk.le
    change W.coeff f d x = 0
    rwa [← hj, Mor.seq_apply]
  refine ⟨liftMap j, hj, hjm, (ExactA.epi_seq (W.paneDown_epic h hc X)).mp ?_,
    W.paneDown_epic h ht Y⟩
  have eq : W.paneDown h hc X ≫ₐ liftMap (Y := W.pane h Y) j = W.paneCoeff h f := hj
  exact eq.symm ▸ hf.pane_exact h ht


theorem Period.pane_exact_pair (hf : W.Period f t)
    {Z : N} {g : W.Mat Y Z} {s : ℝ} (hg : W.Period g s) (e : d - s = t) :
    ExactA (W.paneCoeff h f) (W.paneCoeff h g) := by
  change ExactA (W.coeff f d) (W.coeff g d)
  rw [ExactA.iff_range, hf.range, hg.ker, W.K_eval, e]

end

variable [W.Rich]

theorem pane_short (h : d ≤ w) {t c : ℝ} (ht : t ≤ d)
    (hc : c ≤ d) (he : d - t = c) (X : N) :
    ∃ j : Mor (W.pane (hc.trans h) X) (W.pane h X),
      ShortExactA j (W.paneDown h ht X) := by
  obtain ⟨_, hf⟩ := W.exists_period X t
  obtain ⟨j, _, hj⟩ := hf.pane_short h ht hc he
  exact ⟨j, hj⟩

theorem panel_cocovers (Y : Win C w) :
    ∃ X, ∃ f : Mor Y (W.panel w X), f.Monic :=
  W.cocover_at (killed Y)

theorem panel_cocover (X : N) {Y : Win C w}
    (hr : (len C).profile (incl Y) 0 ≤ W.rank X) :
    ∃ f : Mor Y (W.panel w X), f.Monic :=
  W.cocover_sharp X (killed Y) hr

theorem panel_injective (X : N) {A B : Win C w} {i : Mor A B}
    (hi : i.Monic) (f : Mor A (W.panel w X)) :
    ∃ g, i ≫ₐ g = f :=
  W.injective (X := X) (killed B) (i := incl.map i) hi (incl.map f)


theorem panel_sub_cover {X : N} {Y : Win C w} {f : Mor Y (W.panel w X)}
    (hf : f.Monic) : ∃ g : Mor (W.panel w X) Y, g.Epic := by
  have := W.depthBounded
  refine W.panel_cover X ((len C).profile_monic (f := incl.map f) hf 0 |>.trans ?_)
  exact W.profile_eval_le w X 0

theorem panel_quot_cocover {X : N} {Y : Win C w} {f : Mor (W.panel w X) Y}
    (hf : f.Epic) : ∃ g : Mor Y (W.panel w X), g.Monic := by
  have := W.depthBounded
  refine W.panel_cocover X ((len C).profile_epic (f := incl.map f) hf 0 |>.trans ?_)
  exact W.profile_eval_le w X 0

end OAI.NumberTheory.Langlands.Wires
