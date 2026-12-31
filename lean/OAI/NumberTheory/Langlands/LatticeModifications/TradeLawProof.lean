module

public import OAI.NumberTheory.Langlands.LatticeModifications.Choir.DryDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.TradeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Keen
public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI

import OAI.NumberTheory.Langlands.LatticeModifications.DeskMaker
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Noisy
import OAI.NumberTheory.Langlands.LatticeModifications.RatesFocus
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Eventual shell trading
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Rates Filter Real Compression EN

private theorem fits (t : Tuner) (ι : Type) [Fintype ι] :
    ∀ᶠ m in comap Micro.M atTop, t.Fits m ι := by
  have tc : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  filter_upwards [brashM,tc.eventually (eventually_ge_atTop (t.width ι).C)] with m hm hc
  unfold Tuner.Fits
  rw [← le_log_iff_exp_le (by positivity), log_pow]
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hb : m.lg^200 ≤ m.bits := Nat.le_ceil _
  growth [hb,h2,hm,hc]

variable [WarpSharpAPI]

private theorem sharp (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, ∀ {M} {z : Msg ι Unit M} {σ : ℝ},
      z.Valid → σ ∈ Set.Icc 0 1 → z.Focus B (σ/m.bandwidth) → Sharp m σ z := by
  obtain ⟨c,hc,w⟩ := WarpSharpAPI.warp ι B
  filter_upwards [brashM,tendsto_comap.eventually (eventually_ge_atTop c⁻¹)] with m hm hc'
  intro M z σ hz hσ hf p H P pl x y hx hy g d hd see hg
  obtain ⟨hσ,hσ'⟩ := hσ
  let e := (m.M ^ 130)⁻¹
  have he : e ∈ Set.Icc 0 1 := ⟨by unfold e; positivity, by growth [hm]⟩
  have hb : m.M ^ 3000 ≤ m.bandwidth := by
    have : 3000*m.lg ≤ m.lg^3 := by growth [hm]
    growth unfold [Micro.bandwidth] [this,hm]
  have h : σ/m.bandwidth ∈ Set.Icc 0 1 :=
    ⟨by positivity, by growth [hb,hm,hσ,hσ']⟩
  refine (w pl hz h hf he hx hy hd see (hg.trans ?_)).trans_eq ?_
  · growth [hm,hc,hc',hb,hσ,hσ']
  · dsimp [e]
    rw [sqrt_one,mul_one,div_eq_inv_mul]

variable [ShellAPI] [RipeAPI] [SpliceAPI] [Digit.ShellAPI] {p : Nat.Primes} [Fr.API p.val]

public theorem eventually_dryTrades {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (t : Tuner) (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {K : LabelKit} {R : RateAtlas K} {G : Geo K}
        {Q : Choir R G p}, Q.Valid → Q.DryTrades t h m := by
  have a := eventually_all.mpr fun i => sharp (h.Ax i) ((t.width (h.Ax i)).C + 1)
  have b := eventually_all.mpr fun i => fits t (h.Ax i)
  filter_upwards [a,b,brashM,often_resonant,RipeAPI.ripe_msg h t] with m a b hm hf hr
  intro K R G Q hq
  refine hq.dryTrades hf hm hr ?_
  intro l r σ free iso
  let i : h.Axis m l r := Classical.ofNonempty
  have eq : (h.msg t m l r).σ i = σ := congrFun iso i
  have pos : 0 < σ := eq ▸ (hr l r).valid.1 i
  refine fun _ _ _ pl => a _ (hr l r).valid ⟨pos.le, ?_⟩ (Chassis.focus t (b _) free pos iso) pl
  have := ((hr l r).logs i).1
  rw [eq] at this
  growth [hm,pos,this]

public theorem eventually_trades {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (t : Tuner) (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {K : LabelKit} {R : RateAtlas K} {G : Geo K}
        {Q : Choir R G p}, Q.Valid → Q.Trades t h m := by
  filter_upwards [eventually_dryTrades (p := p) t h] with m hm
  intro _ _ _ _ hq
  exact (hm hq).trades

public theorem Fleet.Rigorous.tradeLaw [GenericKit.{0}] [VelocityKit.{0}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    (hf : f.Rigorous) : f.TradeLaw := by
  intro _ _ _ h
  filter_upwards [eventually_trades (p := p) f.tuner h] with m hm
  intro _ _ _ _ _ _ _ _ _ hd
  rw [(hf.consistent hd).tuner]
  exact hm (hf.consistent hd).choir

end OAI.NumberTheory.Langlands.LatticeModifications
