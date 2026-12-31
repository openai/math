module

public import OAI.NumberTheory.Langlands.AR.BuilderAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cell
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Start cell on a builder's passive row

Given a graded copy inside a register's own windows, matching
specialized page cuts and invariant under gates, build the passive
cell for any pairing with a left row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open scoped Ac

variable {I Ω Ξ : Type} {n : I → ℝ} {R S T : AR n} (v : I)
variable {Y : GradeSys.{0}} (M : Signals Ω Y)
variable {P : T.C} (d : T.Stationary) (reg : AR.Register (Ω × Ξ) P)

/-- A graded copy matching a register on a factor of its alphabet. -/
structure Listing where
  page : Win.Copy Y (d.clock v P)
  gate (e w U) : page.map w (M.pull e w U) =
    (((T.win v).map (reg.gate (e.prodCongr (.refl Ξ))).hom).seg 0 w).push (page.map w U)
  slice {ι : Type} [Fintype ι] (p : Page Ω ι) (z : ι → ℝ) (t : ℝ)
      {w U} (h : M.mark (p.point z) t w U) :
    page.map w U = T.sp v ((reg.book
      ((p.prod (.one Ξ)).point (Sum.elim z 0))).ge t) 0 w

namespace Listing

section
variable {d} {r : R.Stationary} {s : S.Stationary}
    {c : AR.Cylinder P R S} (hc : c.Valid) (ht : c.Clocked d r s)
    (X : R.C) (page : Win.Copy Y (d.clock v P))

include hc
private theorem rk_right (a b) (U : Sb (T.win v P a b)) :
    rk (c.rightWin v X U) = len _ (R.gen X) * rk U :=
  hc.sb_rightWin _ _ _

private theorem right_top (a b) :
    c.rightWin v X (⊤ : Sb (T.win v P a b)) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top (le_of_eq ?_)
  rw [rk_right v hc, Sb.rk_top, Sb.rk_top, T.len_win, S.len_win, hc.unit,
    hc.scales.gen_len, one_mul, mul_one, mul_comm]

/-- Copy to the right of a pairing. -/
def right : Win.Copy Y (s.clock v (c.left.row X)) where
  map w U := c.rightWin v X (page.map w U)
  mass := page.mass
  length w U := by
    rw [rk_right v hc, page.length, T.len_win, S.len_win, hc.unit,
      hc.scales.gen_len, one_mul, mul_one, ← mul_assoc, mul_comm (len _ (R.gen X))]
  meet w U V := by rw [page.meet, hc.rightWin_inf]
  edge ha hw := by
    rw [page.edge ha hw, Win.edge, hc.rightWin_push _ _ le_rfl hw, right_top v hc]; rfl
  layer {w a v'} h U := by
    have ha : 0 + -a ≤ 0 := by simpa using h.nonneg
    have hv : v'.val ≤ w.val + -a := by
      rw [← sub_eq_add_neg]; exact le_sub_iff_add_le'.mpr h.end_le
    rw [← page.layer h, Win.Clock.layer, Win.Clock.layer,
      hc.rightWin_push _ _ ha le_rfl, hc.rightWin_pull _ _ le_rfl hv, ht.right]

theorem right_free (w : PosReal) (U : Sb (R.gen X)) :
    (right v hc ht X page).Free (w := w) (c.left.winSub v (R.sp v U 0 w)) := by
  intro y
  let L := c.left.winSub v (R.sp v U 0 w)
  have h : rk L = 1 * rk (R.sp v U 0 w) := hc.scales.winSub_sb _
  calc
    _ = rk U * rk (page.map w y) := hc.rect_left _ U _
    _ = rk L * rk y := by
      rw [page.length, T.len_win, hc.unit, mul_one, h, one_mul, R.rk_sp,
        ← mul_assoc, mul_comm (rk U)]

end

section
variable {v M} [AR.SatAPI] {b : AR.Builder n (Ω × Ξ)} {δ : b.T.Stationary}
    (L : Listing v M δ b.reg)
    (o : b.Output) (i : ℕ)
    (ht : (b.cyl i).Clocked δ (b.clock i) (b.clock (i+1))) (X : (b.R i).C)

/-- Builder cell on the pairing row at a chosen rung. -/
def cell : Cell (o.ladder.step i) (o.ladder.clock (i+1)) v ((b.R i).fill X) M where
  page := right v (b.valid i) ht X L.page
  mixed U w := right_free v (b.valid i) ht X L.page w U
  slice _ _ p z t {w U} h := by
    exact (congrArg ((b.cyl i).rightWin v X) (L.slice p z t h)).trans
      (o.proj_win i v _ _ _ X 0 w).symm
  gate w U e := by
    let e' := e.prodCongr (.refl Ξ)
    change (b.cyl i).rightWin v X (L.page.map w _) =
      ((((b.R (i+1)).sat.win v).map
        ((o.op i (.gate e')).row.app ((b.R i).fill X))).seg 0 w).push _
    rw [o.gate, L.gate]
    exact ((b.valid i).gate_rightWin _ _ _ _ _ _).symm

end
end Listing
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
