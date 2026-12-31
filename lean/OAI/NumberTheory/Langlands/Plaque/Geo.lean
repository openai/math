module

public import OAI.MeasureTheory.Langlands.ProductOrZero
public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.Jordan
public import OAI.NumberTheory.Langlands.Plaques.PlaqueDefs
public import OAI.Topology.Langlands.CompactOpen
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Geometry of marking labels

A label space has commuting right actions of:
* a locally profinite group J changing the marking;
* an offset group H;
* a compact group V (noise).

The offset action is free even modulo the noise; the J-action too on every
compact subgroup. Together these action coordinates form local charts,
in which the label probability is locally a Haar measure. Away-level
information is discarded by ignoring changes of noise.

The labels available for marking arguments form a plaque algebra, and the
area counted when the coordinates vary in compact regions factors through
regular masks in the offset group. These devices allow us to do
transversal constructions without needing any more quotient spaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque

open _root_.MeasureTheory Set MulOpposite _root_.Topology

variable (J D H : Type) [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

/-- Raw data for a geometry. -/
structure Geo where
  μ : Measure D
  ν : Measure H
  vol : Measure J
  shift : D → H → D
  V : Type
  [group : Group V]
  [top : TopologicalSpace V]
  [meas : MeasurableSpace V]
  noiseMass : Measure V
  blur : D → V → D

variable {J D H}

namespace Geo

open MeasureTheory.Langlands

attribute [instance] group top meas

variable (G : Geo J D H)

def Blur (x y : D) : Prop :=
  ∃ v, G.blur x v = y

abbrev Frame := H × J × G.V

def frameMass : Measure G.Frame :=
  prodOrZero G.ν (prodOrZero G.vol G.noiseMass)

lemma frameMass_eq_prod [SFinite G.vol] [SFinite G.noiseMass] :
    G.frameMass = G.ν.prod (G.vol.prod G.noiseMass) := by
  rw [frameMass, prodOrZero_eq_prod (μ := G.vol), prodOrZero_eq_prod]

def pi (I : Type) [Fintype I] : Geo (I → J) (I → D) (I → H) where
  μ := Measure.pi fun _ => G.μ
  ν := Measure.pi fun _ => G.ν
  vol := Measure.pi fun _ => G.vol
  V := I → G.V
  noiseMass := Measure.pi fun _ => G.noiseMass
  shift d g i := G.shift (d i) (g i)
  blur d v i := G.blur (d i) (v i)

variable [Group J] [MulAction Jᵐᵒᵖ D]

def view (d : D) (f : G.Frame) : D :=
  G.blur (op f.2.1 • G.shift d f.1) f.2.2

variable [Group H] [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]

/-- Geometric law. Standard hypotheses in results will include that
J, D, H are second-countable, locally compact Hausdorff and Borel,
J and H are topological groups, and J is totally disconnected. -/
structure OK : Prop where
  topGroup : IsTopologicalGroup G.V
  compact : CompactSpace G.V
  t2 : T2Space G.V
  countable : SecondCountableTopology G.V
  borel : BorelSpace G.V
  prob : IsProbabilityMeasure G.μ
  haar : IsHaarMeasureForMapOrZero G.ν
  ν_right (a : H) : mapOrZero (· * a) G.ν = G.ν
  vol_haar : IsHaarMeasureForMapOrZero G.vol
  vol_right (a : J) : mapOrZero (· * a) G.vol = G.vol
  noise_prob : IsProbabilityMeasure G.noiseMass
  noise_haar : G.noiseMass.IsHaarMeasure
  shift_one (d) : G.shift d 1 = d
  blur_one (d) : G.blur d 1 = d
  act (d f f') : G.view (G.view d f) f' = G.view d (f * f')

  continuous : Continuous (Function.uncurry G.view)
  invariant (f) : MeasurePreserving (G.view · f) G.μ G.μ
  openMap (d) : IsOpenMap (G.view d)
  chart (d) : ∃ U ∈ 𝓝 (1 : G.Frame), InjOn (G.view d) U
  calibration (d) {U} :
    MeasurableSet U → InjOn (G.view d) U → G.μ (G.view d '' U) = G.frameMass U
  free_offset (d g v) :
    G.view d (g,1,v) = d → g = 1 ∧ v = 1
  free_compact (K : Subgroup J) : IsCompact (K : Set J) → ∀ d, ∀ j ∈ K, ∀ v,
    G.view d (1,j,v) = d → j = 1

lemma OK.isHaarMeasure {G : Geo J D H} (h : G.OK) : G.ν.IsHaarMeasure :=
  h.haar.haar

lemma OK.vol_isHaarMeasure {G : Geo J D H} (h : G.OK) : G.vol.IsHaarMeasure :=
  h.vol_haar.haar

lemma OK.isMulRightInvariant {G : Geo J D H} (h : G.OK) : G.ν.IsMulRightInvariant :=
  ⟨fun a ↦ (mapOrZero_eq_self_iff.mp (h.ν_right a)).2⟩

lemma OK.vol_isMulRightInvariant {G : Geo J D H} (h : G.OK) : G.vol.IsMulRightInvariant :=
  ⟨fun a ↦ (mapOrZero_eq_self_iff.mp (h.vol_right a)).2⟩

structure Large (s : Set D) : Prop extends RegularSet G.μ s where
  invariant (v) : (G.blur · v) ⁻¹' s = s
  smooth : ∀ᶠ j : J in 𝓝 1, (op j • ·) ⁻¹' s = s

structure Small (s : Set D) : Prop extends G.Large s where
  compact : IsCompact (closure s)

structure Matches (P : Plaques J D) : Prop where
  large (s) : s ∈ P.large ↔ G.Large s
  small (s) : s ∈ P.small ↔ G.Small s
  μ (s) : P.μ s = G.μ.real s

end Geo

variable (J D)

omit [MeasurableSpace J] [MeasurableSpace D] in
open Classical in
lemma plaques_nonempty [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [Nonempty D] :
    Nonempty (Plaques J D) := by
  let A := {s : Set D | s = ∅ ∨ s = univ}
  have alg : IsSetAlgebra A := {
    empty_mem := .inl rfl
    compl_mem := by rintro _ (rfl|rfl) <;> simp [A]
    union_mem := by rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [A]
  }
  have trans : ∀ {s}, s ∈ A → ∀ j : J, (op j • ·) ⁻¹' s ∈ A := by
    rintro _ (rfl|rfl) <;> simp [A]
  exact ⟨{
    large := A
    small := A
    alg := alg
    ring := alg.isSetRing
    sub := Subset.rfl
    mono := fun h _ _ => h
    trans := trans
    trans_small := trans
    smooth := by rintro _ (rfl|rfl) <;> simp
    μ s := if s = ∅ then 0 else 1
    nonneg := by intros; split <;> simp
    total := by simp
    add := by rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp
    invariant := by rintro _ (rfl|rfl) <;> simp
  }⟩

variable {J D}

namespace Geo

variable (G : Geo J D H) [Group J] [MulAction Jᵐᵒᵖ D]
  [TopologicalSpace J] [TopologicalSpace D] [Nonempty D]

open Classical in
/-- Geometry as abstract plaque data. Totalized in case of degenerate raw data. -/
def plaques : Plaques J D :=
  if h : ∃ P, G.Matches P then h.choose else (plaques_nonempty J D).some

lemma matches_plaques_of_exists (h : ∃ P, G.Matches P) : G.Matches G.plaques := by
  rw [plaques, dite_eq_left h]
  exact h.choose_spec

end Geo

/-- Pointwise right action on products. Use explicitly. -/
@[reducible]
def piAction (J D : Type) [Group J] [MulAction Jᵐᵒᵖ D] (I : Type) :
    MulAction (I → J)ᵐᵒᵖ (I → D) where
  smul j d i := op (unop j i) • d i
  one_smul d := funext fun i => one_smul Jᵐᵒᵖ (d i)
  mul_smul j j' d := funext fun i =>
    mul_smul (op (unop j i)) (op (unop j' i)) (d i)


namespace Geo

variable (G : Geo J D H) [TopologicalSpace H]

/-- A footprint is the sweep of a point over an archimedean mask,
the representative piece of a transversal. -/
structure Foot where
  base : D
  mask : Jordan G.ν

namespace Foot

variable {G} (a : G.Foot)

def trace : Set D := G.shift a.base '' a.mask

def area : ℝ := G.ν.real a.mask

lemma area_nonneg : 0 ≤ a.area := measureReal_nonneg

variable [Group J] [MulAction Jᵐᵒᵖ D]

def tube (K : Subgroup J) : Set D :=
  G.view a.base '' ((a.mask : Set H) ×ˢ ((K : Set J) ×ˢ Set.univ))

/-- A chart property, including the edge of the mask. -/
def Reads (K : Subgroup J) : Prop :=
  InjOn (G.view a.base) (closure (a.mask : Set H) ×ˢ ((K : Set J) ×ˢ Set.univ))

end Foot
end Geo
end OAI.NumberTheory.Langlands.Plaque
