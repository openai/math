module

public import OAI.NumberTheory.Langlands.BandPhase

/-!
# Stacks for restriction at possibly ramified places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

/-- A band with labels in a specified set; we call it a stack in earnest when they are
a nonempty subset of a single row and the interval respects the span bound. -/
structure Stack (G : Type*) where
  l : ℝ
  r : ℝ
  labels : Finset G

namespace Stack

variable {G : Type*} (X : Stack G)

def band : Band G := (Band.Ico X.l X.r).onLabels X.labels

@[simp] theorem mem_band {s : ℝ} {g : G} :
    (s, g) ∈ X.band ↔ s ∈ Set.Ico X.l X.r ∧ g ∈ X.labels := Iff.rfl

def card : ℝ := X.labels.card

/-- Total order from per-label order. -/
def total (w : ℝ) : ℝ := w * X.card

/-- Per-label order from total order. -/
def ord (b : ℝ) : ℝ := b / X.card

structure Valid (P : PhaseData G) (span : ℝ) : Prop where
  lt : X.l < X.r
  short : X.r - X.l ≤ span
  labels : X.labels.Nonempty
  row : ∀ ⦃g⦄, g ∈ X.labels → ∀ ⦃h⦄, h ∈ X.labels → P.row g = P.row h

/-- Same phase interval, shifted by `j` periods. -/
structure Shift (P : PhaseData G) (j : ℤ) (Y : Stack G) : Prop where
  l : Y.l = X.l + j * P.L
  r : Y.r = X.r + j * P.L
  row : ∀ ⦃g⦄, g ∈ X.labels → ∀ ⦃h⦄, h ∈ Y.labels → P.row h = (P.step ^ j) (P.row g)

/-- `X.Sub Y`: X contains Y on the same slope interval. -/
structure Sub (Y : Stack G) : Prop where
  l : Y.l = X.l
  r : Y.r = X.r
  labels : Y.labels ⊆ X.labels

/-- Split of labels in two nonempty groups; all cross-contacts equal to `c`. -/
structure Split (P : PhaseData G) (c : ℝ) (Y Z : Stack G) : Prop where
  left : X.Sub Y
  right : X.Sub Z
  disjoint : Disjoint Y.labels Z.labels
  cover : ∀ ⦃g⦄, g ∈ X.labels → g ∈ Y.labels ∨ g ∈ Z.labels
  left_nonempty : Y.labels.Nonempty
  right_nonempty : Z.labels.Nonempty
  contact : ∀ ⦃g⦄, g ∈ Y.labels → ∀ ⦃h⦄, h ∈ Z.labels → P.contact g h = c

end Stack

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
