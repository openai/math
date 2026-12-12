module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffExport
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem

/-!
# External measurement algorithm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.External

open AlgebraicGeometry CategoryTheory Matrix
open Effective Codec Deep Groups Measurement Cell Trellis
open J.External (procedure)

local notation "cc" => algebraMap ℚ ℂ

variable (pp : PP)

lemma input_iff (ext : ExternalA pp) (x : Input) :
    (input pp x).Admits ↔ Geometric pp ⊥ x.X := by
  rw [← ext.coverage ⊥ x.n]
  constructor
  · rintro ⟨_,e,he,_⟩
    exact ⟨e,he⟩
  · rintro ⟨e,he⟩
    let y : Problem := { K := ⊥, i := x.n, expr := e }
    obtain ⟨n,_,hn⟩ := ext.input y
    obtain ⟨m,hm⟩ := (ext.frames y x.X).mpr he
    refine ⟨Nat.pair n.unpair.2 m, e, he, ?_⟩
    change e.input.accepts _ ∧ _
    rw [Nat.unpair_pair]
    exact ⟨hn,hm⟩

lemma export_high :
    Can (ALL f : ℤ → Format,
      (SOME N, getE N ∧ₑ INPUT a, ALL _ : N ≤ a, (f a).task) ⟶ₑ (high f).task) := by
  eff_intro f h
  eff_obtain N (w) := h
  rw [high, task_provide]
  eff_use N
  eff_apply Codec.can_pair
  · eff_apply encode (getE N) <;> eff
  eff_apply J.External.can_procedure
  eff_intro a
  rw [task_require]
  eff_intro i
  eff_obtain ha := i
  eff_apply w eff_snd a ha
  eff_apply decode (.int a) <;> eff

section

variable [GeneratorInput]

lemma parse (g : GeometricAlgorithm pp) :
    Can (ALL x : Input, (input pp x).task ⟶ₑ SOME [ERep x.n],
      getE x.n.label ∧ₑ finData x.n ∧ₑ sysPeriodData (Geometric pp) ⊥ x.X) := by
  eff_intro x
  simp only [input, presentation, task_provide, task_require]
  eff_intro h
  eff_obtain e he := h
  eff_have := can_unpair e.input (e.frames pp x.X)
  · eff
  eff_obtain r t ht := (Expr.parse pp) ⊥ x.n e
  · eff_apply GeneratorInput.base
    eff_apply (GeneratorInput.numberField ⊥)
  · eff
  eff_use r
  eff_split
  · eff
  eff_split
  · eff
  eff_apply g.byPeriod.of_made.can
  · eff_apply (GeneratorInput.numberField ⊥)
  · eff
  eff_use t
  eff_split
  · eff
  eff_split
  · eff_apply decode (e.frames pp x.X) <;> eff
  · exact (ht _).mp he

lemma convert [CellAPI] [EtaleAnFacts] (ext : ExternalA pp) (g : GeometricAlgorithm pp)
    (h : Algorithm.Algorithms pp) : Result pp where
  input_iff := input_iff pp ext
  loops := loops pp h
  restrict := restrict pp h
  witnesses := witnesses pp h
  mixed := by
    apply algorithm
    eff_intro x _
    eff_obtain r := (parse pp g) x
    · eff
    eff_obtain N (w) := h.mixed (.of x.n) x.X
    · eff
    · eff
    eff_apply export_high
    eff_use N
    eff_split
    · eff
    eff_intro a ha
    eff_apply export_mixed
    · eff
    eff_apply w eff_snd a ha
    eff
  pure_case := by
    apply algorithm
    eff_intro x
    rw [task_require]
    eff_intro i
    eff_obtain hx := i
    eff_obtain r := (parse pp g) x
    · eff
    eff_obtain N (w) := h.pure_case (.of x.n) x.X hx
    · eff
    · eff
    eff_apply export_high
    eff_use N
    eff_split
    · eff
    eff_intro a ha
    eff_apply export_pure
    · eff
    eff_apply w eff_snd a ha
    eff

end

theorem Theorem.assemblyStep [CellAPI]
    (ext : A.ExternalTheorem) (g : GeometricAlgorithmTheorem)
    (h : Algorithm.EffectiveTheorem) : Theorem := by
  obtain ⟨_,h⟩ := h
  have := g.1
  exact ⟨_, convert comparisonPP ext g.2 h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.External
