module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.DimensionScene
public import Mathlib.Topology.KrullDimension

/-! # Setup for the orbit theorem: frames -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] (σ : Equiv.Perm E)
    (w : List (Step n E)) (l : ℕ)

def trail (l : ℕ∞) : std p k σ w l ⟶ paths p k w where
  app x := ⟨(x.val.1.path,()),std_src x⟩
  naturality _ _ := rfl

/-- Frames over a path are a right torsor. -/
structure Twist where
  turn {A : CommAlgCat.{0} k} : std p k σ w l A → jetPerf p k n E l A → std p k σ w l A
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x g) :
    (std ..).map φ (turn x g) = turn ((std ..).map φ x) ((jetPerf ..).map φ g)
  over {A : CommAlgCat.{0} k} (x : std p k σ w l A) (g) :
    (trail ..).app (turn x g) = (trail ..).app x
  id {A : CommAlgCat.{0} k} (x : std p k σ w l A) : turn x 1 = x
  mul {A : CommAlgCat.{0} k} (x : std p k σ w l A) (g h) :
    turn x (g*h) = turn (turn x g) h
  torsor {A : CommAlgCat.{0} k} (x y : std p k σ w l A) :
    (trail ..).app x = (trail ..).app y → ∃! g, turn x g = y
  columns {A : CommAlgCat.{0} k} [PerfectRing A p]
      (x : std p k σ w l A) {b} (g : Gauge n E (WittVector p A)) :
    Represents x b → Represents (turn x (jetPerf.trunc l g)) (b * laurent g)

/-- Frames as actual bases, modulo congruence (over perfect test rings). -/
structure Columns (A : CommAlgCat.{0} k) [PerfectRing A p] : Prop where
  lifts (x : std p k σ w l A) : ∃ b, Represents x b
  endpoint (x : std p k σ w l A) {b} : Represents x b →
    x.val.1.path.tgt = ((Lats.std p n E A).gauge (inGhost b)).pt
  moduli (y : paths p k w A) (b : Gauge n E (Laurent p A)) :
    y.val.1.tgt = ((Lats.std p n E A).gauge (inGhost b)).pt →
    ∃! x, (trail p k σ w l).app x = y ∧ Represents x b
  ambiguity (x : std p k σ w l A) {b b'} :
    Represents x b → (Represents x b' ↔ (b⁻¹*b').Near l)
  bound (x : std p k σ w l A) {b} : Represents x b → b.Bounded w.length
  lower (u : ℕ∞) (h : (l : ℕ∞) ≤ u) (x : std p k σ w u A) {b} :
    Represents x b → Represents ((lowerStd h).app x) b

structure Environment (X : Space k) : Prop where
  scheme : IsScheme X
  perfect : IsPerfect p X
  scene : Scene X
  dimension : dim X = topologicalKrullDim X.Pt
  dimensionSubset (s : Set X.Pt) :
    IsLocallyClosed s → dimSet s = topologicalKrullDim s

structure FrameConstruction : Prop where
  actor : Environment p k (jetPerf p k n E l)
  atlas : Environment p k (std p k σ w l)
  surj : ZarSurj (trail p k σ w l)
  torsor : Nonempty (Twist p k σ w l)
  columns (A : CommAlgCat.{0} k) [PerfectRing A p] : Columns p k σ w l A

/-- Setup (see also `chain.panel_iso` for the Grassmannian tower). -/
structure Preparation : Prop extends DimensionCounts p k σ w where
  chains : Environment p k (paths p k w)
  frames (l : ℕ) (hl : 0 < l) : FrameConstruction p k σ w l

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
