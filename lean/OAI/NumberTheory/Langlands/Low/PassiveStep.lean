module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Pairs
public import OAI.NumberTheory.Langlands.SpoolDiagonal
public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.ULPlan.PairsStep
import OAI.NumberTheory.Langlands.Low.WindowDeploy
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Passive port via transfer -/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open Law LatticeModifications.Ocarina MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

private theorem passive_pairs [Subsingleton (Eval C)] {B : Ac.{0}} [Tensor B]
    (F : TFun B (FB C)) (J : TFun A B) {d} (hd : 0 < d)
    (h : ∀ X, Pairs (J.toAF.seq (eval F d).toAF) (len C) (eval F d X) (eval F d X)) :
    (port F hd).active.Rote J := by
  intro X n g
  convert h X n g using 1
  funext q
  let E := eval F d
  rw [← (len C).rk_epic_seq (E.mul X (J q.src)).hom_epic,
    ← (len C).rk_seq_monic (∑ _, _) (E.mul X (J q.tgt)).hom_monic]
  unfold Active.trial
  rw [Mor.seq_sum,Mor.sum_seq]
  apply congrArg
  apply Finset.sum_congr rfl
  intro i _
  have k := E.mul_nat (aid X) (J.map (q.arr i))
  rw [E.map_aid] at k
  rw [raₐ% port_wr,← k,raₐ% tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]
  rfl

public theorem passive_step [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    {I : Type} (U : UFrame I) (e : Eval C)
    [Subsingleton (Eval (U.evalLimit e))]
    (S : SpoolData A) (F : TFun A (FB C))
    (h : ∀ X, evlen e (win 1 (F X)) = S.mass X) {d} (hd : 0 < d)
    (G : C → Prop)
    (gs : ∀ {X Y} (f : Mor X Y), f.Monic → G Y → G X)
    (gb : ∀ {X Y}, G X → G Y → G (bip X Y))
    (gw : ∀ X, G (eval F d X))
    (hp : ∀ {X Y}, G X → G Y → Pairs (eval F d).toAF (evlen e) X Y) :
    (port (U.lowSpool e S F h) hd).active.Rote (U.spoolDiagonal _) := by
  refine passive_pairs _ _ hd ?_
  intro X
  let E := eval (U.lowSpool e S F h) d
  let R := U.repeating (Measure.dirac e)
  have t : R.plan.Transfers (fun _ => evlen e) (len R.cat) := by
    have eqn : R.mean = fun _ => evlen e := by
      funext i
      ext Y
      exact (R.atPoint_mean (fun _ => e) i Y).trans (div_one _)
    rw [← eqn]
    exact R.transfers
  have gx : ∀ i, G ((E X).rep i) := fun i => gw (U.spoolEval _ i X)
  exact R.plan.pairs_into (fun _ => (eval F d).toAF)
    (fun x => R.plan.ok_rep (E (U.spoolDiagonal S x))) t
    (fun _ => G) (fun _ => gs) (fun _ => gb) (fun _ => hp) gx gx

end OAI.NumberTheory.Langlands.Low
