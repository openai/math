module

public import OAI.NumberTheory.Langlands.Plaque.Geo
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Plaque geometry in completed measures

On the labels and on archimedean offsets, pass to completed measures.
We retain the calibration. This permits using literally any sets
with null frontier, e.g., when choosing masks.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open MeasureTheory.Langlands

section Measure
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Same space with completed measure. Flag separates label and offset
type tags (one equipped with label actions, the other with group structure). -/
def Completed (_isLabel : Bool) (_μ : Measure X) := X

namespace Completed

variable (l : Bool) (μ : Measure X)

instance : MeasurableSpace (Completed l μ) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ))

instance [Nonempty X] : Nonempty (Completed l μ) :=
  inferInstanceAs (Nonempty X)

def mass : Measure (Completed l μ) := μ.completion

private lemma completed_mp {f : X → X} (p : MeasurePreserving f μ μ) :
    MeasurePreserving (show Completed l μ → Completed l μ from f) (mass l μ) (mass l μ) := by
  let g : Completed l μ → Completed l μ := f
  have m : Measurable g :=
    fun _ hs => NullMeasurableSet.preimage hs p.quasiMeasurePreserving
  refine ⟨m, Measure.ext fun s hs => (Measure.map_apply m hs).trans ?_⟩
  exact p.measure_preimage hs

private lemma completed_prod (ν : Measure Y) [SigmaFinite (mass l μ)] [SigmaFinite ν] :
    MeasurePreserving
      (show Completed l (μ.prod ν) → Completed l μ × Y from id)
      (mass l (μ.prod ν)) ((mass l μ).prod ν) := by
  let f : Completed l (μ.prod ν) → Completed l μ := Prod.fst
  let g : Completed l (μ.prod ν) → Y := Prod.snd
  have mf : Measurable f :=
    fun s hs => NullMeasurableSet.preimage (s := (s : Set X)) hs
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν))
  have mg : Measurable g :=
    fun _ hs => (hs.preimage measurable_snd).nullMeasurableSet
  have m := mf.prodMk mg
  refine ⟨m,(Measure.prod_eq ?_).symm⟩
  exact fun s t hs ht => (Measure.map_apply m (hs.prod ht)).trans
    (Measure.prod_prod (μ := μ) (ν := ν) s t)

instance {J : Type*} [Monoid J] [MulAction Jᵐᵒᵖ X] : MulAction Jᵐᵒᵖ (Completed true μ) :=
  inferInstanceAs (MulAction Jᵐᵒᵖ X)
instance [Group X] : Group (Completed false μ) := inferInstanceAs (Group X)

variable [TopologicalSpace X]

instance : TopologicalSpace (Completed l μ) := inferInstanceAs (TopologicalSpace X)
instance [Group X] [IsTopologicalGroup X] : IsTopologicalGroup (Completed false μ) :=
  inferInstanceAs (IsTopologicalGroup X)
instance [T2Space X] : T2Space (Completed l μ) :=
  inferInstanceAs (T2Space X)
instance [SecondCountableTopology X] : SecondCountableTopology (Completed l μ) :=
  inferInstanceAs (SecondCountableTopology X)
instance [LocallyCompactSpace X] : LocallyCompactSpace (Completed l μ) :=
  inferInstanceAs (LocallyCompactSpace X)

instance [OpensMeasurableSpace X] : OpensMeasurableSpace (Completed l μ) :=
  ⟨by
    intro s h
    let t : Set X := s
    have : MeasurableSet t := OpensMeasurableSpace.borel_le t h
    exact this.nullMeasurableSet⟩

variable [Group X] [MeasurableMul X]

private lemma completed_haar [μ.IsHaarMeasure] :
    (mass false μ).IsHaarMeasure where
  lt_top_of_isCompact _ hK := IsCompact.measure_lt_top (μ := μ) hK
  map_mul_left_eq_self g :=
    (completed_mp false μ (measurePreserving_mul_left μ g)).map_eq
  open_pos u ho hn := by
    let t : Set X := u
    have : 0 < μ t := IsOpen.measure_pos μ ho hn
    exact this.ne'

end Completed
end Measure

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

/-- Same geometry, with labels and offsets given their completed measures. -/
def completion (G : Geo J D H) : Geo J (Completed true G.μ) (Completed false G.ν) where
  μ := Completed.mass true G.μ
  ν := Completed.mass false G.ν
  vol := G.vol
  V := G.V
  noiseMass := G.noiseMass
  shift := G.shift
  blur := G.blur

variable {G : Geo J D H} [Group J] [MulAction Jᵐᵒᵖ D] [Group H]
    [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
    (ok : G.OK)
include ok

lemma OK.completion_measurableMul [MeasurableMul H] : MeasurableMul (Completed false G.ν) where
  measurable_const_mul c :=
    have := ok.isHaarMeasure
    (Completed.completed_mp false G.ν (measurePreserving_mul_left G.ν c)).measurable
  measurable_mul_const c :=
    have := ok.isMulRightInvariant
    (Completed.completed_mp false G.ν (measurePreserving_mul_right G.ν c)).measurable

variable [IsTopologicalGroup J] [LocallyCompactSpace J]
    [SecondCountableTopology J] [BorelSpace J]
    [BorelSpace D]
    [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]

lemma OK.completion : G.completion.OK where
  topGroup := ok.topGroup
  compact := ok.compact
  t2 := ok.t2
  countable := ok.countable
  borel := ok.borel
  prob := ⟨ok.prob.measure_univ⟩
  haar :=
    have := ok.isHaarMeasure
    have := ok.completion_measurableMul
    ⟨inferInstance, Completed.completed_haar G.ν⟩
  ν_right :=
    have := ok.isMulRightInvariant
    fun g =>
      have p := Completed.completed_mp false G.ν (measurePreserving_mul_right G.ν g)
      mapOrZero_eq_self_iff.mpr ⟨p.aemeasurable, p.map_eq⟩
  vol_haar := ok.vol_haar
  vol_right := ok.vol_right
  noise_prob := ok.noise_prob
  noise_haar := ok.noise_haar
  shift_one := ok.shift_one
  blur_one := ok.blur_one
  act := ok.act
  continuous := ok.continuous
  invariant f := Completed.completed_mp true G.μ (ok.invariant f)
  openMap := ok.openMap
  chart := ok.chart
  free_offset := ok.free_offset
  free_compact := ok.free_compact
  calibration d U h i := by
    have := ok.vol_isHaarMeasure
    have := ok.noise_prob
    have := ok.isHaarMeasure
    have := Completed.completed_haar G.ν
    have := ok.borel
    have := ok.countable
    have p := Completed.completed_prod false G.ν (G.vol.prod G.noiseMass)
    let s : Set G.Frame := U
    have m : NullMeasurableSet s G.frameMass := by
      rw [frameMass_eq_prod]
      exact p.measurable h
    have e : G.frameMass s = G.completion.frameMass U := by
      have : SFinite G.completion.vol := inferInstanceAs (SFinite G.vol)
      have : SFinite G.completion.noiseMass := inferInstanceAs (SFinite G.noiseMass)
      rw [frameMass_eq_prod, frameMass_eq_prod]
      exact p.measure_preimage h.nullMeasurableSet
    rw [← e]
    change G.μ (G.view d '' s) = _
    apply le_antisymm
    · obtain ⟨t,l,m',e'⟩ := m.exists_measurable_superset_ae_eq
      exact ((measure_mono (image_mono l)).trans ((ok.law d).le m')).trans_eq (measure_congr e')
    · obtain ⟨t,l,m',e'⟩ := m.exists_measurable_subset_ae_eq
      rw [← measure_congr e', ← ok.calibration d m' (InjOn.mono l i)]
      exact measure_mono (image_mono l)

end OAI.NumberTheory.Langlands.Plaque.Geo
