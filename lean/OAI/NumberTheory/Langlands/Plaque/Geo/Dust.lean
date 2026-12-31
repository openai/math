module

public import OAI.NumberTheory.Langlands.Plaque.Geo.Sandwich
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-! Dust: frontier ambiguity only on a null ordinary plaque. -/

namespace OAI.NumberTheory.Langlands.Plaque.Geo
open Set MulOpposite _root_.MeasureTheory

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [Group H] [TopologicalSpace H]
  {G : Geo J D H} (ok : G.OK) {P : Plaques J D} {s : Set D}
include ok

public lemma OK.closure_eq {j : J} (h : (op j • ·) ⁻¹' s = s) :
    (op j • ·) ⁻¹' closure s = closure s := by
  have eq : (ok.move (1,j,1) : D → D) = (op j • ·) := funext (ok.as_smul · j)
  rw [← eq, Homeomorph.preimage_closure, eq, h]

variable [BorelSpace D]

public lemma Sandwich.large_closure (sw : G.Sandwich P) (hs : s ∈ P.large) :
    G.Large (closure s) where
  measurableSet := isClosed_closure.measurableSet
  null := measure_mono_null frontier_closure_subset (sw.null hs)
  invariant v := by
    have eq : (ok.move (1,1,v) : D → D) = (G.blur · v) := funext (ok.as_blur · v)
    rw [← eq, Homeomorph.preimage_closure, eq, sw.invariant hs]
  smooth := (P.smooth hs).mono fun _ => ok.closure_eq

variable [IsTopologicalGroup J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]

public lemma OK.mask_null (hs : G.Large s) (null : G.μ s = 0)
    (d : D) {w : Set H} (mw : MeasurableSet w) (sub : MapsTo (G.shift d) w s) :
    G.ν w = 0 := by
  let := ok.countable; let := ok.borel
  let := ok.noise_prob; let := ok.vol_isHaarMeasure; let := ok.isHaarMeasure
  obtain ⟨u, hu, ou, one⟩ := mem_nhds_iff.mp hs.smooth
  have inc : G.view d '' (w ×ˢ (u ×ˢ univ)) ⊆ s := by
    rintro _ ⟨⟨h,j,v⟩, ⟨hh,hj,_⟩, rfl⟩
    exact (hs.mem_blur ..).mpr ((Set.ext_iff.mp (hu hj) _).mpr (sub hh))
  have zero := (ok.law d).null (mw.prod (ou.measurableSet.prod MeasurableSet.univ))
    (measure_mono_null inc null)
  simpa [frameMass_eq_prod, (ou.measure_pos G.vol ⟨_, one⟩).ne'] using zero

end OAI.NumberTheory.Langlands.Plaque.Geo
