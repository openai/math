module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Rail.RailCell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TrancheGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelProfit

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Rail

open Combinatorics.Langlands

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : Chart L (Fin 2)} {U : Test₂} {p : ℝ} {n : ℕ}
    {F : FlagChain L n} {T : Fin (n+1) → L}
    (r : Rail c U p F T) {t a : ℝ}


private lemma start_le (n) (x) (hx : 0 ≤ x) : ∑ j : Fin n, start j x ≤ x := by
  cases n with
  | zero => simpa
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp [start]

private lemma stop_le (n) (x) (hx : 0 ≤ x) : ∑ j : Fin n, stop j x ≤ x := by
  cases n with
  | zero => simpa
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    simp [stop]

include r

lemma low (ht : p ≤ t) (ha : a ∈ Icc (-t) p) {x} (h : (c.grade F r.reg).reg x) :
    (c.grade F r.reg).d U x + a * rk x ≤
      (a+t)* ∑ j, loss F T j (x j).val +
        (rawProfit c.reg (c.d U) t + (a+t)*rk (T 0)) := by
  rw [TrancheGrade.d,rk_pi]
  refine le_trans ?_ (add_le_add le_rfl (start_le n _
    (add_nonneg ((c.raw r.valid).profit_nonneg _)
      (mul_nonneg (by linarith [ha.1]) (rk_nonneg _)))))
  rw [Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => r.low_cell ht ha j (h j) (x j).lower

lemma high (last : T (Fin.last _) = ⊤)
    (ht : p ≤ t) (ha : a ∈ Icc (-t) p) {x} (h : (c.grade F r.reg).reg x) :
    (c.grade F r.reg).d U x - (c.grade F r.reg).d U ⊤ +
      a * (rk (⊤ : ∀ j, F.Cell j) - rk x) ≤
      (a+t)* ∑ j, lapse F T j (x j).val + rawPut c.reg (c.d U) (-t) := by
  rw [TrancheGrade.d,rk_pi,rk_pi]
  refine le_trans ?_ (add_le_add le_rfl (stop_le n _ ((c.raw r.valid).put_nonneg _)))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change (c.d U (x j).val - c.d U (F.lo j)) -
      (c.d U (F.hi j) - c.d U (F.lo j)) +
    a * ((rk (F.hi j) - rk (F.lo j)) - (rk (x j).val - rk (F.lo j))) ≤ _
  linarith [r.high_cell last ht ha j (h j) (x j).upper]

lemma beyond (last : T (Fin.last _) = ⊤) (ht : p ≤ t) :
    (ledger (c.grade F r.reg)).bill U t ≤ (ledger c).bill U t := by
  have ha : -t ∈ Icc (-t) p := ⟨le_rfl,by linarith [r.pos]⟩
  have b := (c.grade F r.reg).raw r.valid
  change rawProfit _ _ t + rawPut _ _ (-t) ≤ rawProfit _ _ t + rawPut _ _ (-t)
  apply add_le_add
  · exact b.profit_le fun _ hx => by linarith [r.low ht ha hx]
  · rw [rawPut,sub_le_iff_le_add]
    exact b.profit_le fun _ hx => by linarith [r.high last ht ha hx]

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
