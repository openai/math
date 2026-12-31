module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.TraceMeanPatter
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Segment
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wide

/-!
# Integral reading

Not to be confused with `Anchor` (singular).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Moray Wall AG AG.Space TraceCharge
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

open MGL in
lemma measurable_panel [HaveLocale] (l : S.Scope p) (v : S.FanMap) :
    MeasurableSet (show Set (Unit → AutoSpace S.n F) from v.panel l) := by
  let := (l.setting Unit).action
  have e : l.ballot Unit ⁻¹' v.coin l = v.panel l := v.diagram_preimage_coin l
  exact e ▸ l.measurable_ballot_preimage Unit (v.clopen_coin l)

variable {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  (s : Segment Q)
  (C : Canvas (l.setting Unit)) (α : State g C)

/-- Incidence integral over the offset plaque; before division by
√(reference volume). -/
def Segment.reading : Offset S.n F → ℂ :=
  s.v.traceReading l (voice s.request C α).val

variable [HaveLocale]

lemma Segment.continuous_reading : Continuous (s.reading C α) :=
  s.v.continuous_traceReading l _ (l.integrable_wide Unit _ _)

lemma Segment.reading_eq {u v} (h : s.v.ShiftsTo v u) :
    s.reading C α u = note s.request v C α :=
  h.traceReading l (voice s.request C α).val

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
