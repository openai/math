module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Column
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact

/-! Atomic input to contact approximation. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

/-- Column laws, with the marked-contact comparison across columns. -/
structure Dawn (L : Lens l e A I) where
  F : Palette l
  g : Grid e I
  r : Calibration A F g L.long
  q : g.Col → (I → F.Part) → ℝ
  nonneg : ∀ a o, 0 ≤ q a o
  sum_one : ∀ a, ∑ o, q a o = 1
  reach : ∀ a o, 0 < q a o → Reaches L.J F o
  marginal : ∀ a i t, ∑ o, (if o i = t then q a o else 0) ≤
    Real.exp g.w ^ 3 * (r.r a).p t
  price : ∀ H, L.long ≤ H → ∀ X Y : g.Col → Script A I F.Part,
    let pred := ∑ a, ∑ o, q a o * clash (r.r a).γ (hue (X a) o) (hue (Y a) o)
    let fee := L.fee H (wall g F Finset.univ X) (wall g F Finset.univ Y)
    pred ≤ Real.exp g.w ^ 3 * fee ∧ fee ≤ Real.exp g.w ^ 3 * pred

def Rises (L : Lens l e A I) : Prop :=
  ∀ (F : Palette l) (ε : ℝ), 0 < ε → ∃ d : Dawn L, d.F = F ∧ d.g.w < ε

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
