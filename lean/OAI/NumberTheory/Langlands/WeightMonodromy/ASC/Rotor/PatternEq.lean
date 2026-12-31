module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Weather

/-! Rotor pattern is exactly the winding marker register. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding EN
variable {R : Arith} [R.Coherent] [HaveSys] {N : Sky finiteKit R}
    (G : GLift N) [G.Sound] {A B : Alphabet}

theorem send_weather (x : State G.weather.G A) :
    send (G.regs 1).valid_mount (G.weather.embed x) = G.flag 1 (G.into x) := by
  apply Score2.toScore_injective
  exact Score.ext (funext (G.weather_ge x))

theorem send_thermal (A : Alphabet) (t : ℝ) :
    send (G.regs 1).valid_mount (G.weather.thermal A t) = G.flag 1 (anchor N.gen A t) := by
  rw [Climate.thermal, send_weather, G.into_anchor]

theorem send_tag (h : HasRate N.gen 1) (p : Piece A B) (t : ℝ) :
    send (G.regs 1).valid_mount (G.weather.tag p.port t) = G.flag 1 (readLine N.gen p t) := by
  rw [Climate.tag, Climate.thermal, ← (G.valid_weather h).embed_extend, send_weather]
  rw [G.into_push, G.into_tens, G.into_anchor, G.into_zero]
  rfl

theorem pattern_eq (h : HasRate N.gen 1) :
    pattern (G.regs 1).valid_mount G.weather =
      { bundle := fun A => (G.row 1 A).bdl
        mark := fun {_ B} p => G.flag 1 (readLine N.gen p (volts B)⁻¹) } := by
  rw [pattern]
  congr 1
  funext A B p
  rw [tap, one_div, send_tag G h]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
