module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Aisle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Fleet.Inspection
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}


lemma Machine.basin (m : Machine U β σ μ h cost) : Basin σ β (harbour σ β) := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (f := U.f)
  exact harbour_basin σ (m.coeff ▸ (m.core i).coeff 0 |>.1.le)

namespace Snapshot

variable {m : Machine U β σ μ h cost} {p : ℝ} {a : Aisle m p} (w : Snapshot a)

lemma bill {V} (hv : V ∈ ST.K) (t) :
    Tendsto (fun i => m.s i * (ledger (a.X i).c).bill V t) U.f
      (𝓝 ((ledger w.Y.c).bill V t)) := by
  unfold Book.bill Book.put
  simp_rw [mul_add, mul_sub]
  refine (w.lim hv t).add ((w.lim hv _).sub ?_)
  simp only [ledger,w.rank,w.total]
  exact (a.total V).sub ((a.rank.const_mul _).congr (fun _ => mul_left_comm ..))

lemma tranche_lim {V q} (hv : V ∈ ST.K) (hq : 0 ≤ q) :
    Tendsto (fun i => m.s i * tranche ((ledger (a.X i).c).bill V) q) U.f
      (𝓝 (tranche ((ledger w.Y.c).bill V) q)) := by
  simp_rw [← Flow.tranche_mul]
  exact (Ledger.valid _ hv).bill.tendsto
    (fun i => (Ledger.valid _ hv).bill.mul (m.pos i).le) (w.bill hv) hq

include w in
lemma desk [EnergyTheory.{0}] {C} (hc : drip m C) {e : Form Test₂}
    (he : Tendsto (fun i => m.s i • m.e i) U.f (𝓝 e)) :
    Nonempty (Desk σ (incomeBook μ h) (harbour σ β) e p (C/p^2)) := by
  obtain ⟨t,g⟩ := a.season
  obtain ⟨τ,n,trade⟩ := w.trade
  refine ⟨{
    X := ledger w.Y.c
    τ := τ
    n := n
    s := t.val
    trade := trade
    valid := Ledger.valid _
    centered := w.total
    mass := w.rank
    bridge := Ledger.bridge _
    mem := g
    legal := m.basin.graded.legal g
    fixed := tendsto_nhds_unique t.et he
    room := fun hv _ hq => le_of_tendsto_of_tendsto
      (w.tranche_lim hv hq) (t.wt hv) (.of_forall fun i =>
        mul_le_mul_of_nonneg_left (Ledger.room _ hv ((t.ax i).finite _ hv) hq)
          (m.pos i).le)
    tail := ?_
  }⟩
  have hv := interior_subset (ST.a σ)
  apply le_of_tendsto_of_tendsto (t.wt hv) ((w.tranche_lim hv a.pos.le).add_const _)
  filter_upwards [a.leak hc] with i hi
  rwa [← sub_le_iff_le_add',← mul_sub]

end Snapshot

theorem Machine.fleet [EnergyTheory.{0}] (m : Machine U β σ μ h cost)
    (snaps : ∀ p : ℝ, 0 < p → ∃ a : Aisle m p, Nonempty (Snapshot a)) :
    Nonempty (Fleet σ β cost (incomeBook μ h)) := by
  obtain ⟨a,_⟩ := snaps _ zero_lt_one
  obtain ⟨t,_⟩ := a.season
  obtain ⟨C,hc⟩ := m.drips
  let r (i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ)
  have high : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine ⟨{
    S := harbour σ β
    basin := m.basin
    e := t.val.e
    price := tendsto_nhds_unique (Form.tendsto_iff.mp t.et _ _) m.euler
    r := r
    ε := fun i => C / (r i ^ 2)^2
    high := high
    low := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp high))
    d := fun i => Classical.choice ?_
  }⟩
  obtain ⟨b,⟨w⟩⟩ := snaps (r i ^ 2) (by unfold r; positivity)
  exact w.desk hc t.et

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
