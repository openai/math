module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.TrialContinuity

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Combinatorics.Langlands
open Filter ArithmeticIntersections Arith
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
    {α β : Type} {p : WinRead S}

namespace Grid

inductive Tag (X : C) (α β : Type) : C → Type where
  | row : α → Tag X α β X
  | col : β → Tag X α β X

def paint {F : C → Type} (h : α → F X) (v : β → F X) :
    ∀ {Y}, Tag X α β Y → F Y
  | _, .row a => h a
  | _, .col b => v b

def trial (X : C) : LatExpr (Grid α β) → PPTrial (Tag X α β) ℝ X
  | .leaf (.row a) => .cut (.row a)
  | .leaf (.col a) => .cut (.col a)
  | .leaf (.mark s) => .mark s
  | .sup t u => (trial X t).sup (trial X u)
  | .inf t u => (trial X t).inf (trial X u)

variable (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → S.pred X)

theorem trial_eq (m) :
    p.trial (trial X t) (paint h v) (fun x => m*x) = t.eval (p.cell m h v) := by
  induction t with
  | leaf a => cases a <;> rfl
  | sup _ _ l r => exact congrArg₂ (· ⊔ ·) l r
  | inf _ _ l r => exact congrArg₂ (· ⊓ ·) l r

theorem voids_formula {d} (g : p.Good d) (m : ℝ) :
    p.voids m t h v =
    (max d 0 * S.mass X - p.val (trial X t) (paint h v) (fun x => m*x)) / m := by
  rw [WinRead.voids, gap, top_inf_eq, g.rk_top, WinRead.val, trial_eq]

theorem voids_spin {r : ℝ → WinRead S} (g : WinRead.Smooth r)
    {m : ℝ} (hm : 0 < m) (k d : ℝ) :
    (r (m*d)).voids (m*k) t h v =
    (max d 0 * S.mass X - WinRead.spin r m d (trial X t) (paint h v) (fun x => k*x)) / k := by
  rw [voids_formula _ _ _ (g.good _), div_mul_eq_div_div, sub_div _ _ m, WinRead.spin]
  have hm' : max (m*d) 0 = m * max d 0 := by rw [mul_max_of_nonneg _ _ hm.le,mul_zero]
  simp only [hm', mul_assoc, mul_div_cancel_left₀ _ hm.ne']

end Grid

namespace WinRead

variable [RankQuotients.{0}] [EvalRank] [RedSpTensor] [ChamberGrade]
    {R : Arith} {v : R.Place} (e : v.Eval) (σ : Specialization v) [σ.Good]
    {F : TFun C R.B} (j : S.Emb (R.wireOver F))

theorem chamber_smooth : Smooth (chamber e σ j) where
  good d := chamber_good ..
  slip _ _ _ _ _ t x a := by
    rw [chamber_val, chamber_val, ← rank_map_wire j]
    exact e.abs_trialLen_sub_width_le ..

theorem chamber_voids (d m) (t : LatExpr (Grid α β)) (h : α → S.pred X) (k : β → S.pred X) :
    Continuous (fun e : v.Eval => (chamber e σ j d).voids m t h k) := by
  simp only [fun e => Grid.voids_formula t h k (chamber_good e σ j d), chamber_val]
  exact (continuous_const.sub (Place.Eval.continuous_eval_trialLen ..)).div_const _

end WinRead
end OAI.NumberTheory.Langlands.FundamentalCurve
