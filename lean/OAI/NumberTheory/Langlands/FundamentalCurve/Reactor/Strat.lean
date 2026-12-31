module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trio
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TrancheGrade
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Strat

open Combinatorics.Langlands

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ} (F : FlagChain L n)

def step (x : L) : ∀ j, F.Cell j := fun _ => RankIcc.cut _ x

omit [Ranked L] [CutOK L] in
lemma val (x : L) (j) : (step F x j).val = x ⊓ F.hi j ⊔ F.lo j := rfl

lemma mono : Monotone (step F) := fun _ _ h _ => RankIcc.cut_mono _ h

lemma rank (x : L) : rk (step F x) = rk x := by
  rw [rk_pi]
  exact F.sum_rk_cut x

variable {F} {c : Chart L (Fin 2)}

lemma reg (r : c.IsGrade F) {x} (h : c.reg x) :
    (c.grade F r).reg (step F x) :=
  fun _ => c.reg_sup (c.reg_inf h (r _)) (r _)

lemma degree (r : c.IsGrade F) {x} (h : c.reg x) {V} (hv : V ∈ ST.K) :
    c.d V x ≤ (c.grade F r).d V (step F x) := by
  rw [TrancheGrade.d]
  exact F.le_sum_cellD (c.goodRaw hv) r h

end

variable {X Z L : Plate} {i : X.obj → L.obj} {k : Z.obj → L.obj}
    {n} {F : FlagChain X.obj n} {G : FlagChain Z.obj n} {B : FlagChain L.obj n}
    (t : Trio X Z L i k F G B)


lemma pure (x) : step B (i x) = t.incl (step F x) := by
  funext j
  apply RankIcc.ext
  have e : i x ⊓ (i (F.hi j) ⊔ k (G.hi j)) = i x ⊓ i (F.hi j) := by
    rw [sup_comm]
    exact collapse (t.toDouble.disj _ _).symm (t.fst.mono le_top) (t.fst.mono le_top)
  rw [val,Trio.incl,t.val,val,t.hi,t.lo,e,t.fst.foot.sup,t.fst.inf,sup_assoc]

lemma top (F : FlagChain X.obj n) : step F ⊤ = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [rank,TrancheGrade.rk_grade])

lemma summit : step B (i ⊤) = t.incl ⊤ := by rw [pure t,top F]

end Strat
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
