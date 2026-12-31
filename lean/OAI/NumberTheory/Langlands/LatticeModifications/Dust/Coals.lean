module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
The two cuts of a signed dust letter inside its ambient cell column.
`pit` is the literal kernel candidate. Containment and codegree
formulas use that ambient on both sides of specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
variable {m : Mill K Badge}

namespace Layout

variable {F : AF K C} {p : Porthole F}

def pit (s : Layout m p) (c : Cell Badge) : Sb (F (m.cell c).col) :=
  (F.map (m.cell c).d).pull (s.row c)

end Layout

namespace Chart

variable {G : TFun K N} (g : Chart m G) (R : AF N C)

def coal (c : Cell Badge) : Sb (R (G (m.cell c).col)) :=
  (R.map (g.col c).down).pull (R.map (g.weave.inc c)).range

variable {R} (p : Porthole R)

theorem col_le (c) : (g.layout p).col c ≤ g.coal R c :=
  Mor.ker_le_pull ..

variable {B : Badges} (v : g.Valid B) {c : Cell Badge} (e : c.Fits B)
include v e

theorem pit :
    (g.layout p).pit c =
      (R.map (g.col c).down).pull (R.map (g.mill.cell c).d).ker := by
  change (R.map (G.map _)).pull (R.map (g.row c).down).ker = _
  erw [← Mor.ker_seq,← R.map_seq,← Mor.ker_seq,← R.map_seq]
  exact congrArg (fun f => (R.map f).ker) (v.quotient.test e)

theorem coal_le_pit : g.coal R c ≤ (g.layout p).pit c := by
  rw [g.pit p v e]
  apply Mor.pull_mono
  erw [Mor.range_le_ker_iff,← R.map_seq,
      show g.weave.inc c ≫ₐ (g.mill.cell c).d = 0 from v.signed.complex e,
      R.map_zero]

omit [Measured C] in
lemma epic_down (R : AF N C) : (R.map (g.col c).down).Epic := by
  have h := v.quotient.col e.sub
  have hp : R.map (g.col c).up ≫ₐ R.map (g.col c).down = aid _ := by
    rw [← R.map_seq,h,R.map_aid]
  exact Mor.epic_iff.mpr fun x => ⟨R.map (g.col c).up x,by rw [← Mor.seq_apply, hp, Mor.aid_apply]⟩

omit [Measured C] in
lemma monic_inc (R : AF N C) : (R.map (g.weave.inc c)).Monic := by
  have hp : R.map (g.weave.inc c) ≫ₐ R.map (g.weave.retract c) = aid _ := by
    rw [← R.map_seq,v.signed.split e,R.map_aid]
  refine Mor.monic_iff.mpr fun x hx => ?_
  rw [← Mor.aid_apply x,← hp,Mor.seq_apply,hx,Mor.map_zero]

lemma fee (s) :
    rk ((R.map (g.col c).down).pull s) - rk ((g.layout p).col c) = rk s := by
  have t := Mor.gap_gc (R.map (g.col c).down) ((R.map (g.col c).down).pull s) ⊥
  rw [(g.epic_down v e R).push_pull,Mor.pull_bot,gap,inf_bot_eq,Sb.rk_bot,sub_zero,
    gap,inf_eq_right.mpr (Mor.ker_le_pull ..)] at t
  exact t.symm

lemma coal_rk :
    rk (g.coal R c) - rk ((g.layout p).col c) = len C (R (g.signed c).v) :=
  (g.fee p v e _).trans ((len C).rk_monic (g.monic_inc v e R))

lemma pit_rk :
    rk ((g.layout p).pit c) - rk ((g.layout p).col c) =
      rk (R.map (g.mill.cell c).d).ker := by
  erw [g.pit p v e,g.fee p v e]
  rfl

lemma pit_gap :
    gap ((g.layout p).pit c) (g.coal R c) =
      rk (R.map (g.mill.cell c).d).ker - len C (R (g.signed c).v) := by
  rw [gap,inf_eq_right.mpr (g.coal_le_pit p v e),
    ← g.pit_rk p v e, ← g.coal_rk p v e, sub_sub_sub_cancel_right]

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Dust
