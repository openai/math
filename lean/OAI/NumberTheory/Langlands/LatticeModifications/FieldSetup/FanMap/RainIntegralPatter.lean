module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Chip
public import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Read

/-!
# Single-slot readings

The donor-independent function (to serve as candidate reading in
Exchange) equals a sample at any shifted plaque.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.FieldSetup.FanMap

open MGL ArithmeticShtukas _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (s : S.FanMap)

/-- Unnormalized average. -/
def sample (φ : AutoSpace S.n F → ℂ) : ℂ :=
  ∫ d in s.land, φ d ∂markMeasure S.n F

/-- Unnormalized average at an offset. -/
def patter (φ : AutoSpace S.n F → ℂ) (u : Offset S.n F) : ℂ :=
  s.sample (fun d => φ ((Offset.adel u)⁻¹ • d))

variable (l : S.Scope p) [HaveLocale]
include l

lemma ShiftsTo.sample {s t : S.FanMap} {u : Offset S.n F}
    (h : s.ShiftsTo t u) (φ : AutoSpace S.n F → ℂ) :
    t.sample φ = s.patter φ u := by
  let := l.action
  have e : ((Offset.adel u)⁻¹ • ·) ⁻¹' t.land = s.land := by
    ext d
    refine ⟨fun hd => ?_, fun hd => h.1.land l hd⟩
    have ht : (Offset.adel u)⁻¹ • d ∈ t.land := hd
    simpa using h.2.land l ht
  have emb := (Homeomorph.smul (α := AutoSpace S.n F)
    (Offset.adel u)⁻¹).toMeasurableEquiv.measurableEmbedding
  unfold patter FanMap.sample
  rw [← e]
  exact ((l.geometry_OK.preserving_shift u).setIntegral_preimage_emb emb φ t.land).symm

lemma patter_eq_reading (B : Basic F S.n S.conductor S.b) :
    letI := l.action
    s.patter B.Φ = fun u => l.geometry_OK.reading u (s.chip l).val (B.weight l) := by
  let := l.action
  funext u
  rw [l.geometry_OK.reading_apply,s.chip_val]
  unfold patter sample
  have meas := l.geometry_OK.meas _ ((l.smallUnram_iff _).mpr (s.land_unram l)).1
  rw [← integral_indicator meas]
  exact integral_congr_ae (Filter.Eventually.of_forall fun d => by
    by_cases h : d ∈ s.land <;> simp [Plaques.ind_apply,h]
    rfl)

lemma continuous_patter (B : Basic F S.n S.conductor S.b) : Continuous (s.patter B.Φ) := by
  let := l.action
  rw [s.patter_eq_reading l]
  exact l.geometry_OK.continuous_reading _ _

end LatticeModifications.FieldSetup.FanMap

end OAI.NumberTheory.Langlands
