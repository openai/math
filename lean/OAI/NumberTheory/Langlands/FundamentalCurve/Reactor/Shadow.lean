module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Strat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trio.Duet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Rail.RailScore

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Shadow

open Combinatorics.Langlands

private lemma gap_cell {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n}
    {B : FlagChain L n} (x y : ∀ j, B.Cell j) :
    gap x y = ∑ j, gap (x j).val (y j).val := by
  unfold gap
  rw [rk_pi,rk_pi,← Finset.sum_sub_distrib]
  simp [RankIcc.rk_eq]

variable {X Z L : Plate} {i : X.obj → L.obj} {k : Z.obj → L.obj}
    {n} {F : FlagChain X.obj n} {G : FlagChain Z.obj n} {B : FlagChain L.obj n}
    (t : Trio X Z L i k F G B)


variable {H : L.obj} {T : Fin (n+1) → X.obj}
    (target : ∀ j, i (T j) = (H ⊔ k (G.cut j)) ⊓ i ⊤)

include t target

private lemma gap_target j x :
    gap x (T j) = gap (i x) (H ⊔ k (G.cut j)) := by
  rw [← t.fst.foot.gap,target,gap,gap,
    inf_comm _ (i ⊤),← inf_assoc,inf_eq_left.mpr (t.fst.mono le_top)]

lemma low (x : ∀ j, F.Cell j) :
    (∑ j, Rail.loss F T j (x j).val) ≤ gap (t.incl x) (Strat.step B H) := by
  rw [gap_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Trio.incl,t.val,Strat.val,Rail.loss,gap_target t target,gap_target t target]
  apply le_trans _ (gap_anti_right
    (sup_le_sup (show H ⊓ B.hi j ≤ H from inf_le_left) le_rfl) _)
  rw [gap_eq,gap_eq,gap_eq,t.lo,← FlagChain.lo]
  let y := i (x j).val
  let u := i (F.lo j)
  let z := k (G.lo j)
  have yu : u ≤ y := t.fst.mono (x j).lower
  have e : H ⊔ (u ⊔ z) = u ⊔ (H ⊔ z) := sup_left_comm ..
  have f : y ⊔ z ⊔ (u ⊔ (H ⊔ z)) = y ⊔ (H ⊔ z) := by
    rw [sup_assoc,sup_left_comm z,sup_left_comm z,sup_idem,← sup_assoc,
      sup_eq_left.mpr yu]
  rw [e,f]
  linarith

lemma high (x : ∀ j, F.Cell j) :
    (∑ j, Rail.lapse F T j (x j).val) ≤
      gap (Strat.step B H) (t.incl x ⊔ t.swap.incl ⊤) := by
  rw [gap_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Strat.val,t.join]
  change _ ≤ gap _ (i (x j).val ⊔ k (G.hi j))
  let y := T j.succ ⊓ F.hi j
  have a : Rail.lapse F T j (x j).val = gap y (x j).val := by
    unfold Rail.lapse gap y
    rw [inf_assoc,inf_eq_right.mpr (x j).upper];ring
  have b : gap (i y) (i (x j).val ⊔ k (G.hi j)) = gap (i y) (i (x j).val) := by
    rw [gap,gap,sup_comm,collapse (t.toDouble.disj _ _).symm
      (t.fst.mono le_top) (t.fst.mono le_top)]
  rw [a,← t.fst.foot.gap,← b,gap_eq,gap_eq]
  apply sub_le_sub (rk_mono ?_) le_rfl
  refine sup_le ?_ le_sup_right
  have m : i y ≤ (H ⊔ k (G.hi j)) ⊓ B.hi j :=
    le_inf ((t.fst.mono inf_le_left).trans (by rw [target];exact inf_le_left))
      ((t.fst.mono inf_le_right).trans (by rw [t.hi];exact le_sup_left))
  rw [sup_comm, sup_inf_assoc_of_le _ (show k (G.hi j) ≤ B.hi j by rw [t.hi]; exact le_sup_right)] at m
  exact m.trans (sup_le (le_sup_right.trans le_sup_right)
    (le_sup_left.trans le_sup_left))

end Shadow
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
