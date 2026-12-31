module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Coda
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Shanty
import OAI.NumberTheory.Langlands.DG.SeqUP

/-! # Wiring Escort and T actor interfaces -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

variable [RoofLaw] [Shuttle.TicketLaw] [Years.SummerLaw]

section
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

omit [Years.SummerLaw] in
lemma Festive.encore (k : Festive h) : Encore h :=
  fun hz _ _ => seq.Presents.up (k.whole hz) _

omit [Shuttle.TicketLaw] [RoofLaw] in
lemma Festive.spun [Rollout.Tools] (k : Festive h) : Spun (h := h) := by
  intro A _ e _ s ps x y f z
  have g := (ps.waltz k.X.high).spin f z
  rw [e.actor_map] at g
  exact g

end

variable [Rollout.Tools]

lemma bell : BellLaw where
  tolls d :=
    have k := festive d
    festive_tolls k k.spun

omit [RoofLaw] in
lemma tuning : TuningLaw where
  tuned d :=
    have k := festive d
    festive_tuning k k.spun

lemma drumLaw : DrumLaw where
  beats d V r :=
    have k := festive d
    tuned_beats k k.encore k.spun r V
  blend d r _ _ _ _ p :=
    have k := festive d
    tuned_blend k k.encore k.spun r p

lemma escort : EscortLaw where
  carries d n :=
    have k := festive d
    coda k k.encore n

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
