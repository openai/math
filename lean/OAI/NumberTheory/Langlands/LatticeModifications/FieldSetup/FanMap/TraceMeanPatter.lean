module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Read
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Translated integral readings

A mean of an integrable weight over a moving plaque varies continuously.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace FieldSetup.FanMap

open _root_.MeasureTheory MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (s : S.FanMap) (l : S.Scope p)

local notation "D" => (Unit → AutoSpace S.n F)
local notation "μ" => Plaque.Geo.μ (l.geometry.pi Unit)
local notation "G" => Offset S.n F

def traceReading (Φ : D → ℂ) (u : G) : ℂ :=
  ∫ d : D in s.panel l, Φ (fun i => (Offset.adel u)⁻¹ • d i) ∂μ

variable [HaveLocale]

lemma ShiftsTo.traceReading {s t : S.FanMap} {u : G} (h : s.ShiftsTo t u) (Φ : D → ℂ) :
    s.traceReading l Φ u = ∫ d : D in t.panel l, Φ d ∂μ := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  let m : D ≃ₜ D := Homeomorph.smul (Offset.adel u)⁻¹
  have e : m ⁻¹' t.panel l = s.panel l := by
    ext d
    change ((Offset.adel u)⁻¹ • d () ∈ t.land) ↔ d () ∈ s.land
    refine ⟨fun hd => ?_, fun h' => h.1.land l h'⟩
    simpa using h.2.land l hd
  unfold FanMap.traceReading
  rw [← e]
  exact ((l.geometry_OK.pi Unit).preserving_shift (fun _ => u)).setIntegral_preimage_emb
    m.toMeasurableEquiv.measurableEmbedding _ _

lemma continuous_traceReading (Φ : D → ℂ) (h : Integrable Φ μ) :
    Continuous (s.traceReading l Φ) := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  have o := l.geometry_OK.pi Unit
  have := o.prob
  have : Measure.Regular μ := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let a : C(D × (Unit → G), D) := ⟨_,o.continuous_shift⟩
  let b : C(G × D, D × (Unit → G)) := ⟨fun x => (x.2, fun _ : Unit => x.1),
    continuous_snd.prodMk (continuous_pi fun _ => continuous_fst)⟩
  let k := a.comp b
  have mp (u : G) : MeasurePreserving (k.curry u) μ μ := o.preserving_shift (fun _ => u)
  refine ((continuous_setIntegral (X := D) (s.panel l)).comp
    (Continuous.compMeasurePreservingLp (f := fun _ => h.toL1 Φ) continuous_const
      k.curry.continuous mp (by simp))).congr fun u => ?_
  exact integral_congr_ae (ae_restrict_of_ae
    ((Lp.coeFn_compMeasurePreserving _ (mp u)).trans
      ((mp u).quasiMeasurePreserving.ae h.coeFn_toL1)))

lemma ShiftsTo.disjoint_coin {s t s' t' : S.FanMap} {u : G}
    (h : s.ShiftsTo t u) (h' : s'.ShiftsTo t' u)
    (d : Disjoint (s.coin l) (s'.coin l)) :
    Disjoint (t.coin l) (t'.coin l) := by
  rw [coin_disjoint_iff, Set.disjoint_left] at *
  exact fun _ ht ht' => d (h.2.land l ht) (h'.2.land l ht')

end FieldSetup.FanMap

end OAI.NumberTheory.Langlands.LatticeModifications
