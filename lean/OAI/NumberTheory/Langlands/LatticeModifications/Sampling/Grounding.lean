module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoColor
import OAI.NumberTheory.Langlands.CalibrationLevel

/-!
# Plaque dictionary checkpoints

OK and Matches are crucial; also list common instance assumptions of the abstract
plaque lemmas in the type of Grounding, so they too are checked at the application.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Topology.Langlands

open MGL Plaque

def Grounding {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
    [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
    [SecondCountableTopology J] [BorelSpace J] [TotallyDisconnectedSpace J]
    [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    (G : Geo J D H) (P : Plaques J D) : Prop :=
  G.OK ∧ G.Matches P

variable [HaveLocale] {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p)

theorem grounding :
    letI := l.action
    Grounding l.geometry l.labels :=
  letI := l.action
  ⟨l.geometry_OK,l.geometry_OK.matches⟩

theorem grounding_pi (I : Type) [Fintype I] [DecidableEq I] :
    letI := l.action
    letI := piAction l.J (AutoSpace S.n F) I
    Grounding (l.geometry.pi I) (l.setting I).plaques :=
  letI := l.action
  letI := piAction l.J (AutoSpace S.n F) I
  ⟨l.geometry_OK.pi I,(l.geometry_OK.pi I).matches⟩


theorem colored {K : Subgroup l.J} (hK : IsCO K) {O : Set l.J}
    (ho : IsCompact O)
    (deg : ∀ j ∈ O, logDet (insertPrime (l.localize j)) = 1) :
    letI := l.action
    l.labels.Colorable K (O \ (K : Set l.J)) := by
  let := l.action
  let i := insertPrime.comp l.localize
  exact l.geometry_OK.colorable_of_free hK ho (logDet.comp i).ker
    (fun _ hx => Cal.degree_compact i
      (continuous_insertPrime.comp l.localize_homeo.continuous) hK.isCompact hx)
    (fun _ hx => deg _ hx)
    (fun d j h => l.free_det d j h)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
