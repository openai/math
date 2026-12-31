module

public import OAI.Probability.Langlands.Amal.RainStable
public import OAI.Probability.Langlands.Amal.Resolve
public import OAI.Probability.Langlands.Amal.BridgeDescent
public import OAI.NumberTheory.Langlands.RankAPI
import OAI.Probability.Langlands.Amal.Stock.BridgeBuild

/-!
# Forcing the grid rigidity
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac
open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A

open _root_.MeasureTheory

private theorem prob (d : Shower Λ A) (t : Test S A) (u : ℝ) :
    probAll (d.grid t) u = fun l => d.s.μ.real (Stock.eventAt {z | u ≤ obs t z} l) := by
  funext l
  unfold probAll Measure.real
  rw [d.grid_apply]
  · rfl
  · simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun _ => .iInter (fun _ =>
      measurableSet_le measurable_const (by fun_prop)))

theorem Stock.rigid [RankGenerationAPI] [TensorLawAPI] [Law.LadderAPI] [BridgeDescentAPI]
    [QLinear A] [AllLengths A] [LengthComplete A]
    {W : World A} [LengthComplete W.B]
    (s : Stock Λ W) (ha : BatterySequences A) (hs : HasSeed A) (hd : SectionDescent W.j)
    (ν : Spectrum s.paper) (c : Compression Λ ℕ A) : (s.shower ν c).Rigid := by
  let d := s.shower ν c
  intro t u hu hu'
  obtain ⟨p,h⟩ := c.threshold t hu hu'
  have b : Nonempty (Bridge W.j (probAll (d.grid t) u)) := by
    rw [prob]; exact s.build_bridge ν ha h
  exact BridgeDescentAPI.obstruction ha W.j W.scales hd (d.grid t) u (d.exchangeable t)
    (d.dissociated t) (d.stable hs t) b.some

end OAI.Probability.Langlands.Amal
