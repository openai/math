module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Booth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile

/-!
# Booth of sales from a Down table
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Down ED
open scoped Ac

variable {G : Ac.{0}} [Abel G] {J : Type} {S : Atelier G J}
variable {X Y : G} {x : S.M X} {y : S.M Y}

lemma sound_matrix {s : K0 →+* Mor X X}
    (h : ∀ a, S.Sound x x (s a)) (c d : Col) (M) :
    S.Sound (S.col c x) (S.col d x) (c.lin d s M) := by
  apply (S.col_tray d x).into
  intro j
  apply (S.col_tray c x).out
  intro i
  rw [Col.lin, Pack.inc_lin_proj]
  exact h _

private lemma shear_sub {f : Mor X Y} (hf : S.Sound x y f) :
    S.Sub S.tr (S.plus x y) (S.plus x y) (bip.shear f).hom := by
  have a : S.Sound (S.plus x y) x bip.fst := S.good_fst ..
  have b : S.Sound (S.plus x y) y bip.snd := S.good_snd ..
  have h : S.Sound (S.plus x y) (S.plus x y) (bip.shear f).hom :=
    a.lift (b.add (a.seq hf))
  exact (h.iso le_rfl).sub

variable [Division] {d : Type} [Fintype d] {A : Diagram d G}

/-- Sales from a Down table. `w` will pull back plane widths (and
can incorporate any offset used in the table). -/
def outlet (T : S.Table A) (w : W₂ → Width d) (x : S.M X) : Sales X :=
  fun c U V n W ↦ T.Sale (w W) n (S.col c x) U V

lemma outlet_booth (T : S.Table A) (w : W₂ → Width d) {s : K0 →+* Mor X X}
    (h : ∀ a, S.Sound x x (s a)) :
    Booth s (outlet T w x) where
  left {c} {_ _ _ _} Q := by
    rintro ⟨_, _, _, _, _, e, tray, tile⟩
    exact ⟨_, _, _, _, _, e, tray, tile.bip_left (S.col c x) Q⟩
  right {c} {_ _ _ _} P := by
    rintro ⟨_, _, _, _, _, e, tray, tile⟩
    exact ⟨_, _, _, _, _, e, tray, tile.bip_right (S.col c x) P⟩
  shear {c} {_ _ _ _} M := by
    rintro ⟨_, _, _, _, _, e, tray, tile⟩
    exact ⟨_, _, _, _, _, e, tray, tile.ofSub (shear_sub (sound_matrix h c c M))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
