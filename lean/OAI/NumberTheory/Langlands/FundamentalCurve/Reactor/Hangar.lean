module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Engine.Trip.Airport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Collar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Engine.SealPrice

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
  {m : Machine U β σ μ h cost} {p : ℝ}


namespace Engine.Trip

variable {e : Engine m p} (w : e.Trip)

lemma collar {Y} (s : Y ≤ w.Z) : Collar σ p w.view.c w.X Y (w.manifest.H false) where
  total := w.total
  low r l := by
    obtain ⟨a,rfl,g⟩ := w.bank.pure (l.trans inf_le_right) r
    refine e.low (x := a) ((w.bank.reg_ff _).mp g.regular)
      (w.bank.d_lim g _) (w.bank.rk_lim a) ?_
    have t := w.q.tendsto_gap (w.bank.ff a) (fun i => e.step i (m.anchor i))
    rw [← gap_eq_zero.mpr (l.trans inf_le_left)]
    exact t
  high r l b := by
    obtain ⟨a,rfl,g⟩ := w.bank.pure l r
    rw [w.mass]
    refine e.high (x := a) ((w.bank.reg_ff _).mp g.regular)
      (w.bank.d_lim g _) (w.bank.rk_lim a) ?_
    have t := w.q.tendsto_gap (fun i => e.step i (m.anchor i))
      (w.bank.ff a ⊔ w.dock.ff ⊤)
    rw [map_sup w.q] at t
    rw [← gap_eq_zero.mpr (b.trans (sup_le_sup_left s _))]
    exact t


lemma trade : ∃ τ n, Trade σ p (coreBook w.view.c w.X) (incomeBook μ h) τ n := by
  obtain ⟨Y,s,e⟩ := w.network.exchange w.sep w.mass w.landed
  exact e.trade (w.collar s) w.mass

private lemma converges {V} (hv : V ∈ ST.K) (t) :
    Tendsto (fun i => m.s i * (ledger (e.toAisle.X i).c).call V t) U.f
      (𝓝 ((coreBook w.view.c w.X).call V t)) := by
  let k := w.bank
  have h := k.tab_lim (a := ⊥) (by rw [k.bot]; exact w.law.bot)
    (b := ⊤) k.win bot_le hv t
  rw [tab_congr _ k.lim_bot rfl (k.mono bot_le) bot_le] at h
  exact h.congr fun i => congrArg _ (tab_all _ _ _)


include w in
lemma snapshot : Nonempty (Snapshot e.toAisle) := by
  obtain ⟨Y,f,r,t⟩ := w.view.vault w.X w.sep.left
  have y : rk w.X = rk (⊤ : Y.obj) := t ▸ r.rank _
  have u (V) : Y.c.d V ⊤ = 0 := by rw [← r.d V Y.c.reg_top,t,w.total]
  have b : coreBook w.view.c w.X = ledger Y.c := by
    unfold coreBook ledger
    congr 1
    · exact funext fun V => (u V).symm
    · funext V t'
      exact ((tab_congr _ r.foot.bot t (r.mono bot_le) bot_le V t').symm.trans
        (r.tab_eq Y.c.reg_bot bot_le V t')).trans (tab_all _ _ _)
  exact ⟨{
    Y := Y
    rank := y.symm.trans w.mass
    total := u
    lim hv t' := by rw [← b]; exact w.converges hv t'
    trade := b ▸ w.trade
  }⟩

end Engine.Trip

theorem Machine.snap [EnergyTheory.{0}] [LimAPI.{0,0,0}] [U.CI] (hp : 0 < p) :
    ∃ a : Aisle m p, Nonempty (Snapshot a) := by
  obtain ⟨e⟩ := m.engine hp
  obtain ⟨t⟩ := e.summer_exists
  obtain ⟨w⟩ : Nonempty e.Trip := t.window m.pos m.ground e.rank
  exact ⟨_,w.snapshot⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
