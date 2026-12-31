module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trading
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.FuelPi
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace TrancheGrade

open Combinatorics.Langlands

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : Chart L (Fin 2)} {n : ℕ} {G : FlagChain L n}
    (h : c.IsGrade G) {U : Test₂}

lemma d (U) : (c.grade G h).d U =
    fun x => ∑ j, (c.cell G h j).d U (x j) := by
  funext x
  simp [Chart.grade,Chart.pi,Chart.d]

lemma rk_grade (G : FlagChain L n) :
    rk (⊤ : ∀ j, G.Cell j) = rk (⊤ : L) := by
  rw [rk_pi]
  simp [G.rk_top_cell,G.sum_mass]

lemma total (U) : (c.grade G h).d U ⊤ = c.d U ⊤ := by
  rw [d]
  exact (G.sum_sub (c.d U)).trans (by simp)

lemma cell_total j (U) :
    (c.cell G h j).d U ⊤ = G.mass j * c.θ G j U := by
  change c.d U (G.hi j) - c.d U (G.lo j) =
    G.mass j * ((G.mass j)⁻¹ * (c.d U (G.hi j) - c.d U (G.lo j)))
  rcases (G.le j).eq_or_lt with e|e
  · simp [e]
  · rw [mul_inv_cancel_left₀ (G.mass_pos.mpr e).ne']

lemma profit (hu : U ∈ ST.K) (t) :
    (ledger (c.grade G h)).call U t = ∑ j, (ledger (c.cell G h j)).call U t := by
  simp only [ledger,d]
  exact rawProfit_pi (fun j => (c.cell G h j).raw hu) t

lemma put (hu : U ∈ ST.K) (t) :
    (ledger (c.grade G h)).put U t = ∑ j, (ledger (c.cell G h j)).put U t := by
  change rawPut _ _ _ = _
  rw [d]
  exact rawPut_pi (fun j => (c.cell G h j).raw hu) t

lemma bill (hu : U ∈ ST.K) (t) :
    (ledger (c.grade G h)).bill U t = ∑ j, (ledger (c.cell G h j)).bill U t := by
  unfold Book.bill
  rw [profit h hu, put h hu, Finset.sum_add_distrib]

lemma sum (hu : U ∈ ST.K) (p) :
    tranche ((ledger (c.grade G h)).bill U) p =
    ∑ j, tranche ((ledger (c.cell G h j)).bill U) p := by
  rw [funext (bill h hu)]
  unfold tranche
  rw [integral_finsetSum,Finset.mul_sum]
  exact fun _ _ => (Reactor.Ledger.valid _ hu).bill.cont.integrableOn_Ioc

lemma improves (hu : U ∈ ST.K) (t) :
    (ledger c).bill U t ≤ (ledger (c.grade G h)).bill U t := by
  have p r : (ledger c).call U r ≤ (ledger (c.grade G h)).call U r := by
    rw [profit h hu]
    exact G.rawProfit_le_sum (c.goodRaw hu) h r
  exact add_le_add (p t) (sub_le_sub (p (-t)) (by simp [ledger,total,rk_grade]))

end TrancheGrade
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
