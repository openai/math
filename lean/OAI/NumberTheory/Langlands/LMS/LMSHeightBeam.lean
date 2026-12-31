module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# From a concrete LMS to a single entropy geometry

Paper 7 Wave bridge (new seam route). A `Beam` sees **all** centered
raw points on registers in the transverse metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open EN Lab Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit}

/-- Follow the ray direction `d` for time `t`, from `x`. -/
def flow {X : Type*} [MetricSpace X] (d : ℝ → X) (x : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder atTop fun s : ℝ => interp x (d s) (t / s)

/-- Identifications between a transverse geometry and a World local geometry.
`area` is a positive metric-square and height scale divisor.
We totalize `wk` outside centered points for convenience. -/
structure Beam (F : SGFun K.groupoid (Row.core C)) (area : ℝ)
    (S : LMS C) (d : ∀ A, ℝ → S A) (g : Geo K) where
  area_pos : 0 < area
  start (A) : d A 0 = 0
  speed (A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (d A s) (d A t) = |s - t| * dist (d A 1) 0
  centered (A) {t : ℝ} (ht : 0 ≤ t) : S.Centered (d A t)
  rate (a : Lab K) : g.rate a = dist (d (F.row a) 1) 0 ^ 2 / area
  wk (a : Lab K) : S (F.row a) → State g a
  zero (a) : wk a 0 = 0
  act {a b : Lab K} (e : Gate a b) (x : S (F.row a)) (hx : S.Centered x) :
    wk b (S.act (F.iso e) x) = push e (wk a x)
  mul (a b : Lab K) (x : S (F.row a)) (y : S (F.row b))
      (hx : S.Centered x) (hy : S.Centered y) :
    wk (a.prod b) (S.act (F.mulIso a b) (S.mul x y)) = wk a x ⊗ₑ wk b y
  flows (a : Lab K) (x : S (F.row a)) (hx : S.Centered x) {t : ℝ} (ht : 0 ≤ t) :
    wk a (flow (d _) x t) = warm (wk a x) t
  metric (a : Lab K) (x y : S (F.row a)) (hx : S.Centered x) (hy : S.Centered y) :
    Tendsto (fun t => dist (flow (d _) x t) (flow (d _) y t) ^ 2 / area)
      atTop (𝓝 (dist (wk a x) (wk a y) ^ 2))

end OAI.NumberTheory.Langlands.LMS
