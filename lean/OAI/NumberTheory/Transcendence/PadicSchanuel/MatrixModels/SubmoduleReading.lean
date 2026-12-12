module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixTransport

/-!
# Measurement charts for modular submodules

Define the normalized logarithmic volume and split charts for a family of submodules. An
available chart realizes the measurement at a nonnegative level as the image of a
constant state under a matrix of generators.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState
open scoped Alphabet

variable {ι : Type} {L : ℕ} {I : Type}

@[expose] section

/-- Volume: macroscopically normalized double log-size. Factor 2 for
doubled labels. -/
def volumeHt (s : Scale ι) {b : ι → ℕ} (P : ∀ i, Port L (b i) I) : RealGerm s.U :=
  s.eval (fun i ↦ 2 * Real.log (Nat.card (P i)))

def portVolume (s : Scale ι) {b : ι → ℕ} (P : ∀ i, Port L (b i) I) : ℝ :=
  (volumeHt s P).toReal

abbrev SubBus (c : I → ℕ) := ∀ j, Line (c j)

/-- Data at one port. -/
structure Gauge (L b : ℕ) (I : Type) where
  gen : Matrix I I (R L b)
  coldBits : I → ℕ
  hotBits : I → ℕ
  chart : (SubBus coldBits × SubBus hotBits) ≃ ComplexDigits b I

namespace Gauge

instance (L b : ℕ) (I : Type) : Nonempty (Gauge L b I) := by
  let c := SubBus (fun _ : I ↦ 0)
  have : Unique c := by
    have : Subsingleton (Bits 0) := by simpa [Bits] using (inferInstance : Subsingleton (ZMod 1))
    exact Unique.mk' c
  exact ⟨⟨0, fun _ ↦ 0, fun _ ↦ b, Equiv.uniqueProd _ c⟩⟩

variable [Fintype I]

/-- Physical cold/hot chart realization of an object. -/
def test [StateSpace.Facts] (B : ScaledFamily ι) {b : ι → ℕ} (g : ∀ i, Gauge L (b i) I) (t : ℝ) :
    Register B b I :=
  relabel (fun i ↦ (g i).chart) (pack (anchor B _ 0) (anchor B _ t))

/-- Requirements on a family of gauges. -/
structure Good (g : ∀ b, Port L b I → Gauge L b I) : Prop where
  generates (b) (P : Port L b I) :
    LinearMap.range (g b P).gen.mulVecLin = P
  qiso {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ (g _ (P i)).chart)
  volume {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.eval (fun i ↦ width (SubBus (g _ (P i)).hotBits)) = volumeHt s P
  reads [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι} {b : ι → ℕ}
    (w : CompatibleRadixScale B.toScale b) (P : ∀ i, Port L (b i) I) {t : ℝ} (ht : 0 ≤ t) :
    test B (fun i ↦ g _ (P i)) t =
      matrixImage (fun i ↦ (g _ (P i)).gen) 0 (anchor B _ t)

end Gauge

/-- Assembly node: existence of generators and charts. -/
class HasSubmoduleCharts : Prop where
  solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] :
    ∃ g : ∀ b, Port L b I → Gauge L b I, Gauge.Good g

end

variable [Fintype I]

open Classical in
def gauges (L : ℕ) (I : Type) [Fintype I] : ∀ b, Port L b I → Gauge L b I :=
  if h : ∃ g : ∀ b, Port L b I → Gauge L b I, Gauge.Good g then
    h.choose
  else
    Classical.ofNonempty

section

variable {n : ℕ}

/-- Generator matrix for a port. -/
def portGen (P : Port L n I) : Matrix I I (R L n) :=
  (gauges L I n P).gen

abbrev cold (P : Port L n I) := SubBus (gauges L I n P).coldBits
abbrev hot (P : Port L n I) := SubBus (gauges L I n P).hotBits

/-- The physical chart for a port. -/
def chart (P : Port L n I) : cold P × hot P ≃ ComplexDigits n I :=
  (gauges L I n P).chart

end

variable {b : ι → ℕ}

section

variable [StateSpace.Facts]

/-- Read a port at temperature t (usage: t ≥ 0). -/
@[expose] def reading (B : ScaledFamily ι) (P : ∀ i, Port L (b i) I) (t : ℝ) : Register B b I :=
  relabel (fun i ↦ chart (P i)) (pack (anchor B _ 0) (anchor B _ t))

lemma reading_eq (B : ScaledFamily ι) (P : ∀ i, Port L (b i) I) (t : ℝ) :
    reading B P t =
      relabel (fun i ↦ chart (P i)) (pack (anchor B _ 0) (anchor B _ t)) :=
  rfl

/-- Value at a port, for x in the unit band. -/
@[expose] def valAt {B : ScaledFamily ι} (x : Register B b I) (P : ∀ i, Port L (b i) I) : ℝ :=
  (x ⊓ reading B P 1).length.toReal

end

variable [HasSubmoduleCharts] [Fact L.Prime]

private theorem gauges_good : Gauge.Good (gauges L I) := by
  rw [gauges, dite_eq_left (HasSubmoduleCharts.solution L I)]
  exact (HasSubmoduleCharts.solution L I).choose_spec

lemma range_portGen {n : ℕ} (P : Port L n I) :
    LinearMap.range (portGen P).mulVecLin = P :=
  gauges_good.generates _ _

namespace CompatibleRadixScale

lemma qiso_chart {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ chart (P i)) :=
  gauges_good.qiso w P

variable {B : ScaledFamily ι} (w : CompatibleRadixScale B.toScale b)
include w

lemma mass_hot (P : ∀ i, Port L (b i) I) :
    B.mass (fun i ↦ hot (P i)) = volumeHt B.toScale P :=
  gauges_good.volume w P

variable [StateSpace.Facts]

lemma reading_eq_gen (P : ∀ i, Port L (b i) I) {t : ℝ} (ht : 0 ≤ t) :
    reading B P t = matrixImage (fun i ↦ portGen (P i)) 0 (anchor B _ t) :=
  gauges_good.reads w P ht

variable (P : ∀ i, Port L (b i) I)

lemma length_reading (t : ℝ) :
    (reading B P t).length = algebraMap ℝ _ t * volumeHt B.toScale P := by
  rw [reading_eq, length_relabel (w.qiso_chart P), length_pack, length_anchor, length_anchor,
    map_zero, zero_mul, zero_add, w.mass_hot]

lemma length_reading_one :
    (reading B P 1).length = volumeHt B.toScale P := by
  rw [w.length_reading P, map_one, one_mul]

lemma reading_zero :
    reading B P 0 = anchor B _ 0 := by
  rw [reading_eq, pack_anchor, relabel_anchor (w.qiso_chart P)]

lemma reading_band {t : ℝ} (ht : 0 ≤ t) : (reading B P t).Band 0 t := by
  rw [w.reading_eq_gen P ht]
  exact w.band_matrixImage _ (band_anchor B _ ht le_rfl)

lemma reading_band_one : (reading B P 1).Band 0 1 :=
  w.reading_band P zero_le_one

lemma reading_mono_temp : Monotone (reading B P) := by
  intro t u h
  rw [reading_eq, reading_eq]
  exact relabel_mono (w.qiso_chart P) (pack_mono le_rfl (anchor_mono h))

lemma reading_cap {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) :
    reading B P t ⊓ anchor B _ u = reading B P u := by
  rw [reading_eq, reading_eq, ← relabel_anchor (w.qiso_chart P) u,
    ← relabel_inf (w.qiso_chart P)]
  rw [← pack_anchor, ← pack_inf, inf_eq_left.mpr (anchor_mono hu),
    inf_eq_right.mpr (anchor_mono ht)]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
