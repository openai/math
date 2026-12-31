module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.H0Move
import OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend.CastBridge
import OAI.NumberTheory.Langlands.BUP.IntegralMatch.CastFactor
import OAI.NumberTheory.Langlands.DG.Db.DbPlay

/-! # Performance on the step coin -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Heart

variable {N : Ac.{0}} [Tensor N]

structure Mint.Boost {H : Heart} (Y : Mint H) (s : ActionA H.C N)
    (w : N → ℝ) (p : Performance Y.metal.C N) : Prop where
  up : Nonempty (s.ModData p.action Y.rise)
  factor (a) : Y.metal.price.Factor Y.metal.price (fun x => p.action x a) (w a)

lemma Mint.Boost.H0 {H : Heart} {Y : Mint H} {s : ActionA H.C N}
    {w : N → ℝ} {p : Performance Y.metal.C N}
    (b : Y.Boost s w p) (y : Y.Tails) :
    Nonempty (p.action.ModData s Y.H0) :=
  y.moveH0 b.factor b.up

variable [Db.Law]

lemma Heart.coin_boost (H : Heart) (s : ActionA H.C N) (w : N → ℝ)
    (h : s.Coherent) (g : ∀ a, (s.right a).Scales (w a)) :
    ∃ p, H.coin.Boost s w p := by
  obtain ⟨p,k⟩ := Db.backs h g
  have f : (p.performance k.coherent.sound).action = p.action := p.orch_action _
  refine ⟨p.performance k.coherent.sound, ?_,?_⟩
  · rw [f]; exact k.through
  · rw [f]; exact k.factor

variable {I : Type} {U : UFrame I} {H : I → Heart}
    (w : Seasons U H N)
    [Serre.Available.{0}] [BUP.Law] [U.CI]

lemma Seasons.boost (h : w.Coherent) :
    ∃ p, (stepCoin U H).Boost w.stage w.weight p := by
  choose s g using fun i => (H i).coin_boost (w.t i) (w.rate i) (h i) (w.scales i)
  have t := Db.step_match U (fun i => (H i).C)
  have v := t.toMatches.valid
  let := v.pre_stable
  obtain ⟨k⟩ := (t.safe (s:=s) (fun i => (g i).factor) w.tendsto).cast v
  exact ⟨k.endgame,
    (Db.stepBend U _).bridgeMove k (fun i => (g i).up.some),
    t.factor_cast (fun i => (g i).factor) w.tendsto k⟩

end OAI.NumberTheory.Langlands.LatticeModifications
