module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.RaceAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Racetrack.Season
import OAI.Logic.Langlands.Deliver

/-!
# Unconditional clearing dichotomy
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open Shuttle.Matches Filter

public theorem race : RaceLaw := by
  constructor
  rintro I U B W R e S F K s m z σ stock tips h X ⟨L,b⟩ ε he c hc D hd
  obtain ⟨J, _, cell, M, stock, t⟩ := h.season D hd X b he hc
  dsimp only at t
  rcases Ultrafilter.eventually_or.mp t with yes|no
  · exact Or.inl ⟨J,inferInstance,cell,stock,yes⟩
  · let E i := (S i).E (.atom (z i) (σ i))
    have : ∀ i, Nonempty (Shot (S i).H (W i)) := fun i => ⟨⟨E i,E i,.id _⟩⟩
    have t' : ∀ᶠ i in U.f, ∃ a : Shot (S i).H (W i),
        (a.src.Exact ∧ ∀ Y, len (W i).C (a.src Y) ≤ M * len (S i).H.C Y) ∧
        (a.dst.Exact ∧ ∀ Y, len (W i).C (a.dst Y) = len (W i).C (E i Y)) ∧
        ε/2 ≤ miss (a.g.app (X i)) ∧ ∀ Y ∈ D, bill (a.g.app (Y i)) ≤ c := by
      filter_upwards [no]
      rintro i ⟨a,b,g,h⟩
      exact ⟨⟨a,b,g⟩,h⟩
    obtain ⟨a,u⟩ := U.eventually_exists.mp t'
    exact Or.inr ⟨a, ⟨⟨M,u.mono fun _ y => y.1⟩,
      u.mono (fun _ y => y.2.1), u.mono fun _ y => y.2.2.1⟩, fun Y w =>
      u.mono fun _ y => y.2.2.2 Y w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Console

