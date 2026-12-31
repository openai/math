module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Base

/-!
# Rotations and fusion

Interface for recovering states at a prime, before gauge coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set

/-- Lift changes acting on normalized edges. -/
structure Rotations (D Y : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    [TopologicalSpace Y] where
  rot : D → D → Y → Y
  one (y) : rot 1 1 y = y
  comp (a b c d y) : rot c d (rot a b y) = rot (a*c) (b*d) y
  continuous : Continuous
    (fun p : (kerTime D × kerTime D) × Y => rot p.1.1 p.1.2 p.2)
  central (a : D) (ha : a ∈ Subgroup.center D) (y) : rot a a y = y
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {Y : Type} [TopologicalSpace Y] {A : Arrays ℝ Y}

/-- Rotations on states of an atlas. -/
structure Atlas.Lifts (M : Atlas A) (R : Rotations D Y) where
  r : M.X → D → M.X
  phase (x a) : M.s (r x a) = M.s x - time a
  edge (x y a b) : M.k (r x a) (r y b) = R.rot a b (M.k x y)
  one (x) : r x 1 = x
  mul (x a b) : r (r x a) b = r x (a*b)
  continuous (x) : Continuous (fun l : kerTime D => r x l)
  trans {x y} : M.s x = M.s y → ∃ l : kerTime D, r x l = y

def Arrays.Fuses {I : Type} (R : Rotations D Y) (s : I → ℝ) (e : I → I → Y) : Prop :=
  ∀ i j, i ≠ j → s i = s j →
    ∃ l : kerTime D, ∀ k, k ≠ i → k ≠ j →
      e j k = R.rot l 1 (e i k) ∧ e k j = R.rot 1 l (e k i)

structure Arrays.Fusion (A : Arrays ℝ Y) (R : Rotations D Y) : Prop where
  good : A.Good
  rotate {I : Type} [Finite I] {s : I → ℝ} {e} : A.possible s e →
    ∀ a : I → D, A.possible (fun i => s i - time (a i))
      (fun i j => R.rot (a i) (a j) (e i j))
  fuse {I : Type} [Finite I] {s : I → ℝ} {e} : A.possible s e → Fuses R s e
  reverse {s : Bool → ℝ} {e v} : A.possible s e → A.possible s v →
    e false true = v false true → e true false = v true false

def Arrays.Closed (A : Arrays ℝ Y) : Prop :=
  ∀ (I : Type) [Finite I],
    IsClosed {p : (I → ℝ) × (I → I → Y) | A.possible p.1 p.2}

/-- Anchor-row construction. -/
def RotatingAtlasResult : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {A : Arrays ℝ Y} {R : Rotations D Y},
    A.Fusion R → A.Closed → ∃ M : Atlas A, Nonempty (M.Lifts R)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
