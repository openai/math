module

public import OAI.NumberTheory.Langlands.CutTilt

/-!
# One section instrument

Interface for degree construction and random evaluation in alignment.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric

/-- Replace one entry. -/
def set {T L : Type*} (Y : T → L) (x : T) (b : L) : T → L := by
  classical
  exact fun y => if y = x then b else Y y

/--
A section system for one probe: `T` torsion group, `L` lattice of stable cuts,
`H` available twists. For a twist `h` and assignment of cuts on `T`,
`mass` counts the rank of twisted sections constrained to land in
the indicated cuts under torsion evaluation; `read` is the image cut
under one evaluation.
-/
structure Instrument (T L H : Type*) where
  wt : H → ℤ
  center : ℤ → H
  mass : H → (T → L) → ℝ
  read : H → (T → L) → T → L

namespace Instrument

variable {T L H : Type*} [CompleteLattice L] (I : Instrument T L H)

/-- Twists related by adding a point: multiplication/division rule. -/
structure Step (h k : H) (x : T) : Prop where
  wt : I.wt k = I.wt h + 1
  mass (Y : T → L) : I.mass k (set Y x ⊥) = I.mass h (set Y x ⊤)

variable [AddCommGroup T] [Ranked L]

structure Good : Prop where
  wt_center (d) : I.wt (I.center d) = d
  mass_mono (h) : Monotone (I.mass h)
  mass_super (h) : Supermodular (I.mass h)
  mass_usc (h) : letI := Ranked.metricSpace L; UpperSemicontinuous (I.mass h)
  mass_bot (h) : I.mass h ⊥ = 0
  mass_center_top : ∃ c : ℝ, ∀ d : ℤ, d * rk (⊤ : L) + c ≤ I.mass (I.center d) ⊤
  read_mono (h) : Monotone (I.read h)
  read_le (h Y) : I.read h Y ≤ Y
  mass_set (h Y x b) : b ≤ Y x →
    I.mass h (set Y x b) = I.mass h Y - rk (I.read h Y x) + rk (I.read h Y x ⊓ b)
  read_compare {h k} : I.wt h + 2 ≤ I.wt k → I.read h ≤ I.read k
  translate (h) (a : T) : ∃ k, I.wt k = I.wt h ∧
    ∀ Y, I.mass k Y = I.mass h (fun x => Y (x + a))
  exists_succ (h x) : ∃ k, I.Step h k x
  exists_pred (k x) : ∃ h, I.Step h k x
  step_one {h k} : I.wt k = I.wt h + 1 → ∃ x, I.Step h k x

/-- Degree evaluated at a cut. -/
def val (a : L) : EReal :=
  ⨅ d : ℤ, (↑(I.mass (I.center d) (fun _ => a) - d * rk a) : EReal)

/-- Degree. Under validity hypotheses agrees with `val`. -/
def degree : Degree L := by
  classical
  exact if h : ∃ D : Degree L, ∀ a, D a = I.val a then h.choose else 0

end Instrument
