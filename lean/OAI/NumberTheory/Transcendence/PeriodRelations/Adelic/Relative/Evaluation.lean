module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Functoriality
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Diagonal.Basic

/-!
# Reading one system

Structure for the Relative Detector. "Read" one system H (in dual conventions,
input H is dual of manuscript target). Give a reader V (dual of manuscript
source). At the front of its coordinate list sits H — as a subsystem, in
Betti, étale, and de Rham. Undualized, we have the split-coordinate
surjection, kernel frame, and lifts of target frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter KaehlerDifferential
open scoped Topology Polynomial LaurentSeries

attribute [local instance 2500] Ring.toIntAlgebra AddCommGroup.toIntModule

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Intertwines with the coordinate injection. -/
structure Fits {m n C : Type} [Zero C] (e : m ↪ n)
    (h : Matrix m m C) (v : Matrix n n C) : Prop where
  front (i j) : v (e i) (e j) = h i j
  back (i) : i ∉ Set.range e → ∀ j, v i (e j) = 0

structure Ahead (e : m ↪ n) (H : System A m) (V : System A n) : Prop where
  frame (x) : Fits e (H.frame x).val (V.frame x).val
  tr {x y} (p : πpath x y) : Fits e (H.tr p).val (V.tr p).val
  sweep {x y} (p : Wire x y) : Fits e (H.sweep p).val (V.sweep p).val
  W : Fits e H.W V.W

/-- A reading. We will ask also for Quiet (trivial local monodromy at
infinity) but can impose this separately. -/
structure Read (H : System B m) (ι : Type) where
  L : Screen B
  n : Type
  [dec : DecidableEq n]
  [fin : Fintype n]
  V : System L.R n
  port : m ↪ n
  ahead : Ahead port (H.pull L.loc) V
  probe : ι → Probe V.toCore
  diagonal (i a) : IsDiagonal ((probe i).wave a)
  echo : Echo probe
  gas : ∃ S : Submodule ℤ B, S.FG ∧ 1 ≤ S ∧
    ∀ (l : ℕ) [NeZero l] (D : Type) [CommRing D] [Algebra L.R D] [Algebra.Etale L.R D]
      [Module.Finite L.R D] (T : Tags V l D), ∀ i, Audible (probe i) S T

attribute [instance] Read.dec Read.fin

/-- Rotation trick reducing Quiet. -/
class Rotate : Prop where
  exists_quiet
      {B : Type} [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra.FiniteType ℚ B]
      {m : Type} [DecidableEq m] [Fintype m] {H : System B m}
      (r : Read H Unit) (c : Bˣ) (hc : IsUnit (r.L.Δ.eval c.val)) :
    ∃ q : Read H Unit, Quiet q.V.toCore

lemma Fits.map {m n C D : Type} [Zero C] [Zero D] {e : m ↪ n} {h : Matrix m m C} {v : Matrix n n C}
    (s : Fits e h v) (f : C → D) (hf : f 0 = 0) : Fits e (h.map f) (v.map f) where
  front i j := congrArg f (s.front i j)
  back i hi j := (congrArg f (s.back i hi j)).trans hf

lemma Ahead.pull {e : m ↪ n} {H : System A m} {V : System A n}
    (h : Ahead e H V) (f : A →+* B) :
    Ahead e (H.pull f) (V.pull f) where
  frame x := h.frame (pi f x)
  tr p := h.tr (p.map (pi f))
  sweep p := h.sweep (send f p)
  W := h.W.map _ (map_zero _)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
