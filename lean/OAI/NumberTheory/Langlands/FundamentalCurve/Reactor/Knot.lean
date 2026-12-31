module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Separate
public import OAI.Optimization.Langlands.CellProfit
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps
import OAI.NumberTheory.Langlands.FuelProfit

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Optimization.Langlands
open Entangle
open scoped Matrix.Norms.Elementwise
variable {L : Type} [CompleteLattice L] [Ranked L]
variable [CutOK L]

/-- Relation H between [a,X] and [b,Y] of equal rank: H has the
'rank of a graph', needn't be a graph. -/
structure Knot (c : Chart L (Fin 2)) (a X b Y H : L) : Prop where
  sep : Separate c X Y
  x : a ≤ X
  y : b ≤ Y
  left : a ≤ H
  right : b ≤ H
  sub : H ≤ X ⊔ Y
  reg : c.reg H
  ra : c.reg a
  rb : c.reg b
  rank : rk H = rk X + rk b
  size : rk H = rk Y + rk a

def nick (a X H : L) : ℝ := rk (H ⊓ X) - rk a

def patchProj (X Y H : L) : L := (H ⊔ Y) ⊓ X

variable {c : Chart L (Fin 2)} {U : Test₂} {a X b Y H : L}

private theorem cp_le (hu : U ∈ tests (Fin 2))
    (x : a ≤ X) (ra : c.reg a) (rx : c.reg X)
    {t m} (h : ∀ W, c.reg W → a ≤ W → W ≤ X →
      c.d U W - c.d U a - t * (rk W - rk a) ≤ m) :
    cellProfit c.reg (c.d U) x t ≤ m :=
  ((c.slice x ra rx).raw hu).profit_le fun W r => h W.val r W.2 W.3

theorem le_cp (hu : U ∈ tests (Fin 2))
    (x : a ≤ X) (ra : c.reg a) (rx : c.reg X)
    {W} (r : c.reg W) (lo : a ≤ W) (hi : W ≤ X) (t : ℝ) :
    c.d U W - c.d U a - t * (rk W - rk a) ≤ cellProfit c.reg (c.d U) x t :=
  ((c.slice x ra rx).raw hu).net_le (x := ⟨W,lo,hi⟩) r t

lemma Separate.projection (s : Separate c X Y) (r : c.reg H) (h : H ≤ X ⊔ Y) :
    c.reg (patchProj X Y H) ∧
    rk H = rk (H ⊓ Y) + rk (patchProj X Y H) ∧
    ∀ U ∈ tests (Fin 2), c.d U H ≤ c.d U (H ⊓ Y) + c.d U (patchProj X Y H) := by
  -- supermodularity twice
  refine ⟨c.reg_inf (c.reg_sup r s.right) s.left,?_,?_⟩
  · have m := rk_sup_add_rk_inf (H ⊔ Y) X
    rw [sup_assoc,sup_comm Y,sup_eq_right.mpr h,rank_sep s.disjoint] at m
    unfold patchProj
    linarith [rk_sup_add_rk_inf H Y]
  · intro U hu
    have d := bill hu r s.right
    have m := bill hu (c.reg_sup r s.right) s.left
    rw [sup_assoc,sup_comm Y,sup_eq_right.mpr h,s.deg hu] at m
    unfold patchProj
    linarith

namespace Knot
variable (n : Knot c a X b Y H)
include n

omit [CutOK L] in
lemma symm : Knot c b Y a X H :=
  ⟨n.sep.symm,n.y,n.x,n.right,n.left,n.sub.trans (sup_comm ..).le,n.reg,n.rb,n.ra,n.size,n.rank⟩

lemma defect : rk X - rk (patchProj X Y H) = nick b Y H := by
  unfold nick
  linarith [(n.sep.projection n.reg n.sub).2.1,n.rank]

omit [CutOK L] in
lemma nick_nn : 0 ≤ nick a X H := sub_nonneg.mpr (rk_mono (le_inf n.left n.x))

lemma transfer (hu : U ∈ tests (Fin 2)) {t k l : ℝ}
    (lo : ∀ N, c.reg N → a ≤ N → N ≤ H ⊓ X →
      c.d U N - c.d U a - t * (rk N - rk a) ≤ k)
    (hi : ∀ V, c.reg V → patchProj X Y H ≤ V → V ≤ X →
      c.d U V - c.d U X + t * (rk X - rk V) ≤ l) :
    cellProfit c.reg (c.d U) n.x t + c.d U H - c.d U X - c.d U b ≤
      cellProfit c.reg (c.d U) n.y t + k + l := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add,← le_sub_iff_add_le]
  apply cp_le hu _ n.ra n.sep.left
  intro W r s w
  have g := rk_sup_add_rk_inf H W
  have d := bill hu n.reg r
  have p := c.reg_sup n.reg r
  have klo := lo _ (c.reg_inf n.reg r) (le_inf n.left s) (inf_le_inf_left _ w)
  obtain ⟨rv,m,e⟩ := n.sep.projection p (sup_le n.sub (w.trans le_sup_left))
  have inc : patchProj X Y H ≤ patchProj X Y (H ⊔ W) :=
    inf_le_inf (sup_le_sup le_sup_left le_rfl) le_rfl
  have khi := hi _ rv inc inf_le_right
  have z := le_cp hu n.y n.rb n.sep.right (c.reg_inf p n.sep.right)
    (le_inf (n.right.trans le_sup_left) n.y) inf_le_right t
  linear_combination d + e U hu + klo + khi + z + t * g + t * n.rank - t * m

lemma transfer_tail (hu : U ∈ tests (Fin 2)) {t u : ℝ} (ht : |t| ≤ u) :
    cellProfit c.reg (c.d U) n.x t + c.d U H - c.d U X - c.d U b ≤
      cellProfit c.reg (c.d U) n.y t +
      (cellProfit c.reg (c.d U) n.x u + 2*u*nick a X H) +
      ((cellProfit c.reg (c.d U) n.x (-u) - (c.d U X - c.d U a) + -u * (rk X - rk a)) +
        2*u*nick b Y H) := by
  rw [abs_le] at ht
  apply n.transfer hu
  · intro N r lo hi
    have d := le_cp hu n.x n.ra n.sep.left r lo (hi.trans inf_le_right) u
    have m : (u-t)*(rk N-rk a) ≤ 2*u*nick a X H :=
      mul_le_mul (by linarith) (sub_le_sub (rk_mono hi) le_rfl)
        (sub_nonneg.mpr (rk_mono lo)) (by linarith)
    linarith
  · intro V r lo hi
    have p : a ≤ patchProj X Y H := le_inf (n.left.trans le_sup_left) n.x
    have d := le_cp hu n.x n.ra n.sep.left r (p.trans lo) hi (-u)
    have m : (t+u)*(rk X-rk V) ≤ 2*u*nick b Y H := by
      rw [← n.defect]
      exact mul_le_mul (by linarith) (sub_le_sub le_rfl (rk_mono lo))
        (sub_nonneg.mpr (rk_mono hi)) (by linarith)
    linarith

end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
