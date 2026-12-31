module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer
public import OAI.NumberTheory.Langlands.ED.Framed.TileShift
import OAI.NumberTheory.Langlands.ED.Energy
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.DeskDisplay
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade

/-!
# Goals and cheap paths
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open Analysis.Langlands

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open ED Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable {X : L.Spool} {d : Type} [Fintype d]
variable {D : Desk L ι J K b P} {m : Marking K b}
variable [AddCommMonoid P] [LE P]
variable {t : Tube ι d X} {a : ED.Shape d} {z : K.T n} {δ : ℝ}

namespace Goal

variable {Y Z : L.Spool} {e : Type} [Fintype e]

public lemma pads {v : Tube ι d (X.tensor Y)} {p} (h : D.Goal m t a z δ)
    (hm : D.m.Valid) (hp : t.Pads v p) : D.Goal m v a z δ := by
  intro f φ hf
  rw [hp.p, ← Framed.map_comp]
  exact h _ _ (hf.pulls hm (Later.wr1 X hp.pos) p hp.act)

public lemma diff {u : Tube ι e Y} {v : Tube ι (d ⊕ e) (X.tensor (Y.tensor Z))}
    {p q a' z' δ'} (ht : D.Goal m t a z δ) (hu : D.Goal m u a' z' δ')
    (hm : D.m.Valid) (hx : X.Pos) (hy : Y.Pos) (hv : t.Weave u v p q) :
    D.Goal m v (shapeDiff a a') (z'-z) (δ'+δ) := by
  intro f φ hf
  exact Aim.diff (ht _ _ (hf.pulls hm (Later.wr1 X (hy.tensor hv.pos)) p hv.left))
    (hu _ _ (hf.pulls hm ((Later.wr1 Y hv.pos).wl hx) q hv.right))
    (Framed.Splits.map hv.splits φ)

end Goal

public lemma Powered.cheap [NeZero n] {s ℓ} (h : D.Powered m s ℓ)
    (ht : t.Works D.back s) (hg : D.Goal m t a 0 δ) {η} (he : δ < η) :
    ∃ g : Signed d, g.shape = a ∧
      ∀ j W V, (Reading.fixed (t.act (D.pick j))).beta (spoolMeter X).height
        (t.p.toll W V g).term ≤ η * D.weight j := by
  obtain ⟨f,φ,hf⟩ := h.toReady.realizes ht.pos ht.paints
  obtain ⟨v,hv,hd⟩ := hg f φ hf
  let w := m.point.comp v.toAddMonoidHom
  have hw : Square.mapP_rat ℝ w = m.mark ∘ₗ (Square.map v) :=
    Square.ext_sq (by
      intro x
      rw [Square.mapP_rat_sq, LinearMap.comp_apply, Square.map_sq, m.mark_sq]; rfl)
  rw [map_zero, dist_zero_right, ← LinearMap.comp_apply, ← hw] at hd
  obtain ⟨g,hg,he'⟩ := exists_path w (hd.trans_lt he)
  refine ⟨g,hg,fun j W V =>
    (Framed.toll_le w _ _ (h.rates t ht.pos ht.paints f φ hf v hv j) ..).trans ?_⟩
  exact mul_le_mul_of_nonneg_right he'.le (K.weight_pos _).le

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
