module

public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Finite metric nets

Measurable choice directly via mathlib's `SimpleFunc.nearestPt`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite net with radius at most `r`. -/
def Net (s : Finset X) (r : ℝ) : Prop := ∀ x, ∃ y ∈ s, dist y x ≤ r

/-- The nearest-point selection need not be part of the net. -/
def Nearest (s : Finset X) (q : X → X) : Prop :=
  ∀ x, q x ∈ s ∧ ∀ y ∈ s, dist (q x) x ≤ dist y x

lemma Net.dist_nearest {s : Finset X} {r : ℝ} (h : Net s r) {q : X → X}
    (hq : Nearest s q) (x : X) : dist (q x) x ≤ r :=
  let ⟨_, h₁, h₂⟩ := h x
  ((hq x).2 _ h₁).trans h₂

lemma exists_net [CompactSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset X, Net s r := by
  obtain ⟨s,_,f,h⟩ := (isCompact_univ (X := X)).finite_cover_balls hr
  refine ⟨f.toFinset, fun x => ?_⟩
  obtain ⟨y,w⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
  obtain ⟨hy,hx⟩ := Set.mem_iUnion.mp w
  exact ⟨y, f.mem_toFinset.mpr hy, (dist_comm ..).le.trans (Metric.mem_ball.mp hx).le⟩

lemma Net.nearest [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Finset X} {r : ℝ} (h : Net s r) :
    ∃ q : SimpleFunc X X, Nearest s q := by
  obtain ⟨y, hy, _⟩ := h (Classical.ofNonempty)
  let f := Fintype.equivFin s
  let e (n : ℕ) : s := if w : n < _ then f.symm ⟨n,w⟩ else ⟨y,hy⟩
  let p (n : ℕ) := (e n).1
  refine ⟨SimpleFunc.nearestPt p (Fintype.card s), fun x => ⟨?_, fun z hz => ?_⟩⟩
  · exact (e (SimpleFunc.nearestPtInd p _ x)).2
  have w : p (f ⟨z,hz⟩) = z := by
    dsimp only [p,e]
    rw [dite_eq_left (f ⟨z,hz⟩).isLt]
    simp
  have a := SimpleFunc.edist_nearestPt_le p x (f ⟨z,hz⟩).isLt.le
  rwa [w, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at a

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
