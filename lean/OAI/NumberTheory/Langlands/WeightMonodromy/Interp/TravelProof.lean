module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Rated.Mail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Ticket.Counter
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Window
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-! Power transfer for arithmetic interpolation. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [PeriodRings] [CornerAPI]
    [EN.PredictionResults] [EN.InformationBoundResults]

open Ticket

private theorem travel_pulse (armed : Armed) (pr : Pressure) [Scope]
    {p : ℕ} [Fact p.Prime] (X : Input p)
    {T : ∀ [Tick], ℝ} {B : ∀ [Tick], Pack.Box ℚ_[p]}
    (big : Huge (glim T)) (valid : Often B.Valid) (time : glim T ≺ₙ glim B.m)
    (slack : glim B.err ≺ₙ glim B.m)
    {E : ∀ [Tick], Finset Nat.Primes} (small : glim (Pack.mass E) ≺ₙ glim T)
    {cost : ∀ [Tick], ℝ} (budget : glim cost ≺ₙ glim B.m)
    (band : Often (∀ k ∈ Pack.source T, k ∉ E → Pack.Near B cost (X.s k 1)))
    {k : ∀ [Tick], Nat.Primes} {j : ∀ [Tick], ℕ}
    (range : Often (Pack.InRange T k j)) :
    ∃ z : ∀ [Tick], ℝ, glim z ≺ₙ glim B.m ∧ Often (Pack.Thin B z (X.s k j)) := by
  by_cases g : Often (k ∈ X.good)
  swap
  · refine ⟨B.err,slack,?_⟩
    pulse [often_not.mpr g,valid] with e v
    rw [X.s_of_notMem e]
    exact zero_thin v
  obtain ⟨clk,nT,nB,nE,nC⟩ := slow_clock (inv_pos.mpr big.pos)
    big.infinitesimal_inv slack.div_infinitesimal small.div_infinitesimal
    budget.div_infinitesimal
  rw [←glim_div] at nB nE nC
  have gd : GoodScale B := by
    have le := (time.lt (by pulse [valid] with v; exact v.pos.le)).le
    refine ⟨valid,big.mono le, (between.trans credit).moderate.of_negligible
      (nT.mono (time.inv big.pos.ne').le), nB⟩
  obtain ⟨K,d,c,rated⟩ := armed.rated X (m := (pass X B).m)
    (by intro; exact Nat.add_pos_left (pass X B).pos _)
  let q : ∀ [Tick], Shot := ⟨k,j,.low⟩
  have ep : Often (Endpoint X q) := by pulse [g,range] with g r; exact ⟨rfl,g,r.1⟩
  have post := rated.postage big nT nE
  have reach : ink 3 ≤ ink (returned (pass X B) c (stops T) q) := by
    refine (gd.rackup rated).send pr post (limited_std ((1/10 : ℝ)⁻¹)).moderate ?_ ep ?_ ?_
    · intro l mem
      refine gd.dust X ?_ nC
      pulse [mem,band] with m b
      exact b l (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp m).2
    · pulse
      exact mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast k.property.one_lt.le))
    · pulse [range] with r
      exact r.2
  apply gd.recovery (X := X) (a := X.a k j) _ (ink_le_iff.mp reach)
  pulse [rated.ok,ep,post.loaded.valid] with h e v
  exact echo_of_return h e v

public theorem travel_of_armed (armed : Armed) (pr : Pressure) : Travel := by
  intro p _ X I U T B ready source k j range
  obtain ⟨E,c,small,budget,band⟩ := source
  let : Scope := ⟨I,U⟩
  obtain ⟨z,h⟩ := travel_pulse armed pr X
    (T := T Tick.val) (B := B Tick.val)
    (E := E Tick.val) (cost := c Tick.val)
    (k := k Tick.val) (j := j Tick.val)
    ready.big ready.valid ready.time ready.slack small budget band range
  exact ⟨fun i => @z ⟨i⟩, h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
