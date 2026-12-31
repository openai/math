module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trading
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Budget
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TailGate
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TrancheGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {L : Type} [CompleteLattice L] [Ranked L]

def spill (c : Chart L (Fin 2)) (T : Test₂) (p : ℝ) :=
  (c.w T).toReal - tranche ((ledger c).bill T) p

variable [CutOK L] {T : Test₂} {p : ℝ}

theorem spill_le {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    {c : Chart L (Fin 2)} {d : Chart M (Fin 2)}
    (ht : T ∈ ST.K) (fin : d.w T ≠ ∞) (hp : 0 ≤ p)
    (le : ∀ t, p ≤ t → (ledger c).bill T t ≤ (ledger d).bill T t) :
    c.w T ≠ ∞ ∧ spill c T p ≤ spill d T p ∧
    (c.w T).toReal ≤ (d.w T).toReal + 4*p^2*rk (⊤ : L) := by
  rw [Ledger.value d ht] at fin
  obtain ⟨a,b,e⟩ := Ledger.transfer c (Ledger.valid d ht).bill fin ht hp le
  unfold spill
  rw [Ledger.value d ht]
  exact ⟨a,sub_le_iff_le_add'.mpr b,e⟩

private theorem costsStage {n} {G : FlagChain L n} {c : Chart L (Fin 2)}
    (ht : T ∈ ST.K) (g : c.Good G) :
    let r := ((c.centerGrade G g.reg).w T).toReal
    let v := ∑ j, G.mass j * (c.θ G j T)^4
    (c.w T).toReal ≤ r + v + rk (⊤ : L) ∧
    ∀ t : ℝ, 0 < t → spill c T t ≤ r + v/t^2 := by
  have s := g.state_r_eq 0 0 ht
  rw [State.r,c.state_w _ _ _ ht,← Chart.grade_w g.reg ht] at s
  change _ - c.g G T T = _ at s
  rw [Chart.g_apply] at s
  have fin : (c.grade G g.reg).w T ≠ ∞ := by
    rw [Chart.grade_w _ ht];exact g.finite _ ht
  have h t (ht' : 0 ≤ t) := spill_le ht fin ht' (fun u _ => TrancheGrade.improves g.reg ht u)
  dsimp only
  constructor
  · have m : ∑ j, G.mass j * (c.θ G j T * c.θ G j T) ≤
        (∑ j, G.mass j * (c.θ G j T)^4) + rk (⊤ : L) := by
      rw [← G.sum_mass, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_add_one]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((c.θ G j T)^2-1)]) (G.mass_nonneg j)
    linarith [(h 0 le_rfl).2.2]
  · intro t tp
    apply le_trans (h _ tp.le).2.1
    rw [spill,TrancheGrade.sum g.reg ht]
    have m : ∑ j, G.mass j * (c.θ G j T)^2 ≤
        (∑ j, tranche ((ledger (c.cell G g.reg j)).bill T) t) +
        (∑ j, G.mass j * (c.θ G j T)^4)/t^2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => Ledger.glimpse _ ht tp (G.rk_top_cell j)
        (TrancheGrade.cell_total g.reg j T)
    simp only [← sq] at s
    linarith

theorem Light.costs {I} {U : UFrame I} {s : I → ℝ} {P : I → Plate}
    (l : Light U s P T)
    (ht : T ∈ ST.K) (pos : ∀ i, 0 < s i)
    {R : ℝ} (r : Tendsto (fun i => s i * rk (⊤ : (P i).obj)) U.f (𝓝 R)) :
    (∃ b, ∀ᶠ i in U.f, s i * ((P i).c.w T).toReal ≤ b) ∧
      ∃ C, ∀ t : ℝ, 0 < t → ∀ᶠ i in U.f, s i * spill (P i).c T t ≤ C/t^2 := by
  obtain ⟨n,F,g,r0,C,hC⟩ := l
  constructor
  · refine ⟨1 + C + (R+1), ?_⟩
    filter_upwards [hC,r0.eventually (gt_mem_nhds zero_lt_one),
      r.eventually (gt_mem_nhds (lt_add_one R))] with i hi h0 h1
    linarith [mul_le_mul_of_nonneg_left (costsStage ht (g i)).1 (pos i).le]
  · refine ⟨1+C,fun t tp => ?_⟩
    filter_upwards [hC,r0.eventually (gt_mem_nhds (show 0 < 1/t^2 by positivity))] with i hi h0
    apply le_trans (mul_le_mul_of_nonneg_left ((costsStage ht (g i)).2 t tp) (pos i).le)
    rw [mul_add,← mul_div_assoc,add_div 1 C]
    exact add_le_add h0.le (by gcongr)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
