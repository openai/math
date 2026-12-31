module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.SquareWindow
import OAI.NumberTheory.Langlands.FundamentalCurve.FocusPath
import OAI.NumberTheory.Langlands.FocusArrow
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Grid

open Combinatorics.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C} {α β : Type}

def both (h : α → S.pred X) : Bool × α → S.pred (X ⊗ₒ X)
  | (false,a) => S.ten.cyl X (h a)
  | (true,a) => S.ten.lcyl X (h a)

theorem both_app {T : WireSys C} (e : S.Emb T) (h : α → S.pred X) :
    (fun a => e (both h a)) = both (fun a => e (h a)) := by
  funext ⟨b,a⟩
  cases b
  · exact e.app_cyl ..
  · exact e.app_lcyl ..

def pick (b : Bool) : Grid α β → Grid (Bool × α) (Bool × β)
  | .row a => .row (b,a)
  | .col a => .col (b,a)
  | .mark t => .mark t

def square (t : LatExpr (Grid α β)) :=
  t.map (pick false) ⊔ t.map (pick true)

def addMark (t : LatExpr (Grid α β)) (x : ℝ) := t ⊔ .leaf (.mark x)

variable {p : WinRead S} {d : ℝ}

private theorem cell_square (g : p.Good d)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → S.pred X) (m : ℝ) :
    (square t).eval (p.cell m (both h) (both v)) =
      p.ten.cyl X (t.eval (p.cell m h v)) ⊔ p.ten.lcyl X (t.eval (p.cell m h v)) := by
  unfold square; refine congrArg₂ (· ⊔ ·) ?_ ?_
  · rw [LatExpr.eval_map]
    apply t.eval_rel (fun a b => a = p.ten.cyl X b)
    · rintro _ _ _ _ rfl rfl; exact (p.ten.cyl_sup ..).symm
    · rintro _ _ _ _ rfl rfl; exact (p.ten.cyl_inf ..).symm
    · intro a; cases a with
      | row | col => exact g.sp_cyl ..
      | mark => exact (g.cyl_mark ..).symm
  · rw [LatExpr.eval_map]
    apply t.eval_rel (fun a b => a = p.ten.lcyl X b)
    · rintro _ _ _ _ rfl rfl; exact (p.ten.lcyl_sup ..).symm
    · rintro _ _ _ _ rfl rfl; exact (p.ten.lcyl_inf ..).symm
    · intro a; cases a with
      | row | col => exact g.sp_lcyl ..
      | mark => exact (g.lcyl_mark ..).symm

theorem tight {r : ℝ → WinRead S} (sq : WinRead.SquareTest r)
    (g : ∀ s, (r s).Good s) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → S.pred X) :
    Mesh.Tight s (S.mass X)
      (fun x => (r (m*s)).voids m (addMark t x) h v)
      ((r (m*s)).voids m (square t) (both h) (both v)) := by
  rw [WinRead.voids, cell_square (g _)]
  exact sq hs hm _

end OAI.NumberTheory.Langlands.FundamentalCurve.Grid
