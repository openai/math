module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Moon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Cropping the active tape to a slot

The crescent phase is defined on this smaller tape bundled with
the neutral marker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Ambient R] {G : Type} (V : Bay R G)

def zone (b : Plate) : V.tape.Cut := ⨆ g, V.slot g b.a

/-- Slot geometry through age `b.a`. -/
structure Spans (b : Plate) : Prop where
  neutral : V.tape.Neutral
  mono (g) : MonotoneOn (V.slot g) (Set.Icc 0 b.a)
  zero (g) : V.slot g 0 = ⊥
  direct : iSupIndep fun g => V.slot g b.a
  rat : V.tape.Rational (V.zone b)

variable {V} {b : Plate} (h : V.Spans b)

namespace Spans

/-- Cropped tape. -/
@[implicit_reducible] def crop : R.Bundle := h.rat.subbundle

def band (g : G) (s : ℝ) : h.crop.Cut :=
  (V.zone b).incl.pull (V.slot g s)

def step (κ : ℝ) (g : G) (s : ℝ) : h.crop.Cut :=
  h.band g (rise b κ 0 s)

theorem band_eq (g : G) {s : ℝ} (hs : s ∈ Set.Icc 0 b.a) :
    (V.zone b).incl.push (h.band g s) = V.slot g s := by
  rw [band, Mor.push_pull, Sb.range_incl, inf_eq_left]
  have ha : b.a ∈ Set.Icc 0 b.a := ⟨hs.1.trans hs.2, le_rfl⟩
  exact (h.mono g hs ha hs.2).trans (le_iSup (fun g => V.slot g b.a) g)

private theorem band_direct (ha : b.a ∈ Set.Icc 0 b.a) :
    iSupIndep (fun g => h.band g b.a) := by
  intro g
  apply disjoint_iff.mpr
  apply (V.zone b).incl_monic.push_injective
  rw [(V.zone b).incl_monic.push_inf, Mor.push_bot]
  simp_rw [(V.zone b).incl.gc.l_iSup, h.band_eq _ ha]
  exact disjoint_iff.mp (h.direct g)

private theorem band_cover (ha : b.a ∈ Set.Icc 0 b.a) :
    (⨆ g, h.band g b.a) = ⊤ := by
  apply (V.zone b).incl_monic.push_injective
  rw [Mor.push_top, Sb.range_incl, (V.zone b).incl.gc.l_iSup]
  simp_rw [h.band_eq _ ha]
  rfl

end Spans

theorem rise_mem (ok : b.OK) (κ z s : ℝ) : rise b κ z s ∈ Set.Icc 0 b.a := by
  unfold rise
  exact ⟨mul_nonneg ok.age.le (le_min zero_le_one (le_max_left ..)),
    mul_le_of_le_one_right ok.age.le (min_le_left ..)⟩

theorem Spans.phase (Y : R.Bundle) (ok : b.OK) {κ : ℝ} (pos : 0 < κ) (le : κ ≤ 1) :
    Phase (Sb.pair h.crop.gen Y.gen) (fun g => h.band g b.a) (h.step κ) := by
  have ha : b.a ∈ Set.Icc 0 b.a := ⟨ok.age.le, le_rfl⟩
  constructor
  · exact h.band_cover ha
  · intro g
    apply disjoint_iff.mpr
    simp_rw [← IndepPair.leftHom_apply, ← RankHom.map_iSup, ← map_inf,
      disjoint_iff.mp (h.band_direct ha g), map_bot]
  · intro g s t k
    apply Mor.pull_mono _ (h.mono g (rise_mem ok ..) (rise_mem ok ..) ?_)
    unfold rise
    gcongr
    exact ok.age.le
  · intro g t
    exact Mor.pull_mono _ (h.mono g (rise_mem ok ..) ha (rise_mem ok ..).2)
  · intro g t ht
    have k : rise b κ 0 t = 0 := by
      simp [rise, max_eq_left (div_nonpos_of_nonpos_of_nonneg ht pos.le)]
    apply (V.zone b).incl_monic.push_injective
    rw [Spans.step, h.band_eq _ (rise_mem ok ..), k, h.zero, Mor.push_bot]
  · intro g
    have le' : 1 ≤ 1 / κ := (one_le_div pos).mpr le
    rw [Spans.step, rise, sub_zero, min_eq_left (le'.trans (le_max_right 0 _)), mul_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay
