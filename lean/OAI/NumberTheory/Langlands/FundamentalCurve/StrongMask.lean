module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI

/-! Strengthened payout masks. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

structure Mask.StrongLaws {t : VTape R G} {w : ℝ} (m : Mask t w) (ε : ℝ) :
    Prop extends m.Laws ε where
  upper {B : R.Bundle} (hB : B.Neutral) {X : B.Cut} (hX : t.s.Core B X)
      {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    rk (m.locus B X [⟨a,b,⊥⟩]) / t.k.mult ≤ B.degree.capacity X (w - (b-a) + ε)

def HasMasksStrong (t : VTape R G) : Prop :=
  ∀ {w : ℝ}, 0 ≤ w → ∀ {ε : ℝ}, 0 < ε → ∃ m : Mask t w, m.StrongLaws ε

lemma HasMasksStrong.hasMasks {t : VTape R G} (h : t.HasMasksStrong) : t.HasMasks := by
  intro w hw ε he
  obtain ⟨m,hm⟩ := h hw he
  exact ⟨m,hm.toLaws⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class StrongMaskGeometry : Prop where
  hasMasksStrong {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
      {t : VTape R G} {m : ℝ} (ht : t.k.Good t.s m)
      {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ} (hw : t.Wave p W a) :
    t.HasMasksStrong

lemma maskGeometry_of_strong [StrongMaskGeometry] : MaskGeometry where
  hasMasks ht _ _ _ hw := by
    intro w
    exact VTape.HasMasksStrong.hasMasks (StrongMaskGeometry.hasMasksStrong ht hw)

end OAI.NumberTheory.Langlands.FundamentalCurve
