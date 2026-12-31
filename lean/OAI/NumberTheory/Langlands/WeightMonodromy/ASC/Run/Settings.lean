module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Knobs
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Settings for passive sensor

Plug the knobs into our error bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open Real

abbrev settings (T ε B C δ N J τ : ℝ) : Knobs :=
  let s := T^(1/8 : ℝ)
  ⟨T, ε, B, C, δ, N, J, τ,
   s, 1/B^10, B/√J, s/B^6, s/B^8, exp T/B^80, B^10, B^2*√T⟩

structure Envelope (T B C δ N J : ℝ) : Prop where
  b : 10^100 ≤ B
  t : B^10000 ≤ T
  c : 1 ≤ C
  cb : C ≤ B
  d : 0 ≤ δ
  db : δ ≤ 1/B^100
  n : 0 < N
  nb : N ≤ B
  j : T^20 ≤ J
  jb : J ≤ exp T/√T

variable {T B C δ N J : ℝ} (ε τ : ℝ)

section

variable (h : Envelope T B C δ N J)

local notation "k" => settings T ε B C δ N J τ

include h

private theorem leak : 0 < (k).leak ∧ (k).leak ≤ 1/(exp T)^2 := by
  dsimp only [settings, Knobs.leak]
  constructor <;> growth unfold [Knobs.tail] [h.b, h.t]

private theorem noise : (k).noise ≤ (k).α/2 := by
  dsimp only [settings, Knobs.noise, Knobs.roughness, Knobs.price, Knobs.a]
  growth unfold [Knobs.tail] [h.b, h.t, h.c, h.cb]

private theorem budget : 0 < (k).budget ∧ (k).budget ≤ T^(0.3:ℝ)/exp T := by
  dsimp only [settings, Knobs.budget, Knobs.a]
  constructor <;> growth [h.b, h.t]

private theorem energy : 0 < (k).energy ∧ (k).energy ≤ T^(0.3:ℝ)/exp T := by
  dsimp only [settings, Knobs.energy, Knobs.a]
  constructor <;> growth [h.b, h.t, h.c, h.cb]

private theorem allowance : 0 < (k).allowance ∧ (k).allowance ≤ √T/exp T := by
  dsimp only [settings, Knobs.allowance, Knobs.a]
  constructor <;> growth [h.b, h.t, energy ε τ h, budget ε τ h]

private theorem bill : 0 < (k).bill ∧ (k).bill ≤ T^(0.9:ℝ)/exp T := by
  dsimp only [settings, Knobs.bill, Knobs.power, Knobs.price, Knobs.scale, Knobs.a]
  constructor <;> growth [h.b, h.t, h.c, h.cb, energy ε τ h, allowance ε τ h]

private theorem miss : 0 < (k).miss ∧ (k).miss ≤ 1/J := by
  dsimp only [settings, Knobs.miss, Knobs.rect, Knobs.tiny]
  constructor <;> growth [h.b, h.t, h.n, h.nb, h.j, h.jb]

private theorem err : 0 < (k).err ∧ (k).err ≤ B^20/J := by
  dsimp only [settings, Knobs.err, Knobs.sensor, Knobs.a]
  constructor <;> growth [h.b, h.t, h.c, h.cb, h.j, h.jb, budget ε τ h, miss ε τ h]

private theorem drift : (k).drift ≤ 1/B^50 := by
  dsimp only [settings, Knobs.drift, Knobs.scale, Knobs.loss, Knobs.area, Knobs.mass, Knobs.a]
  growth [h.b, h.t, h.j, err ε τ h, allowance ε τ h]

private theorem paid : (k).rate * (k).bill ≤ 1/B^50 := by
  dsimp only [settings, Knobs.rate, Knobs.area, Knobs.mass, Knobs.a]
  growth [h.b, h.t, h.j, bill ε τ h]

private theorem opposite : (k).norm * (k).opp ≤ 1/B^50 := by
  dsimp only [settings, Knobs.norm, Knobs.opp, Knobs.tail]
  growth [h.b, h.t, h.j, h.d, h.db]

private theorem error : (k).J * (k).slack ≤ 1/B^50 := by
  dsimp only [settings, Knobs.slack, Knobs.norm, Knobs.tiny]
  growth [h.b, h.t, h.j, h.jb, leak ε τ h]

private theorem margin : (k).total < (k).kick := by
  apply lt_of_le_of_lt (add_le_add (add_le_add (add_le_add
    (drift ε τ h) (paid ε τ h)) (opposite ε τ h)) (error ε τ h))
  dsimp only [settings, Knobs.kick]
  growth [h.b, h.t]

theorem Envelope.tune (lo : τ ∈ Set.Icc (10*C) B) : Tune k := by
  refine ⟨?_, ?_, h.c, h.d, h.n, ?_, lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, noise ε τ h, margin ε τ h⟩
  all_goals dsimp only [settings]; growth [h.b, h.t, h.j]

end

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
