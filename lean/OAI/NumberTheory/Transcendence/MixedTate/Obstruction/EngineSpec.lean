module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineDefs

/-! # Two-ended tensor obstruction with a midpoint

A pair of arithmetic tensors is supposed to represent the *same*
complex tensor at the reference embedding. On a positive proportion of
conjugates they are simultaneously priced, but each in its own layout,
below the cost for all station bits at the midpoint between the layouts.

This interface covers the geometry-independent arithmetic and label
relay parts of P2 prop:obstruction ("Obstruction for chains").
-/

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine

open Tensor Real

/-- Shapes, midpoint layout, size envelope. -/
structure Scene where
  U : ℕ
  E : Type
  [finE : Fintype E]
  [neE : Nonempty E]
  k : ℕ
  r : ℕ
  d : ℕ
  a : Plane
  b : Plane
  y : Plane
  u : Bool → Fin k → Plane
  sites : Set Plane
  big : 10^8 ≤ (U : ℝ)
  r_pos : 0 < r
  d_pos : 0 < d
  k_le : (k : ℝ) ≤ U
  bits_le : bits E ≤ U
  r_le : logb 2 r ≤ U
  d_le : logb 2 d ≤ U
  ha : a ∈ sites
  hb : b ∈ sites
  hy : y ∈ sites
  hu (s j) : u s j ∈ sites
  width : Width sites 100
  tri : perim3 a b y ≤ 10
  dst : dist a b ≤ 10
  mid (s : Bool) (j) : dist (u s j) y = dist (u false j) (u true j) / 2
  diam (j) : dist (u false j) (u true j) ≤ 10

attribute [instance] Scene.finE Scene.neE

namespace Scene
variable (c : Scene)

abbrev In := Entry c.E c.k

abbrev N : ℝ := c.U

def target : ℝ :=
  perim3 c.a c.b c.y * logb 2 c.r + dist c.a c.b * logb 2 c.d

def layout (s : Bool) : Layout Plane c.In :=
  (Layout.atom c.a _).prod ((Layout.atom c.b _).prod
    (Layout.pi fun j => Layout.atom (c.u s j) _))

structure Pair where
  H : ℝ
  L : ℝ
  P : ℝ
  Q : ℝ
  δ : ℝ
  A : Bool × c.In → qbar
  ref : c.In → ℂ
  one_H : 1 ≤ H
  one_L : 1 ≤ L
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  ref_budget : c.N ^ 10000 * L ≤ P
  save_budget : c.N ^ 10000 * H ≤ δ * Q
  height : Arith.affineHeight A ≤ H
  house (g : GQ) (i) : ‖(g (A i) : ℂ)‖ ≤ (2 : ℝ) ^ H
  center (s i) : ‖(A (s,i) : ℂ) - ref i‖ ≤ (2 : ℝ) ^ (-P)
  size (i) : ‖ref i‖ ≤ (2 : ℝ) ^ L
  readout : Readout c.r c.d ref L (1 / c.N ^ 200)
  cheap : Arith.Often δ fun g => ∀ s,
    ∃ Y ∈ Dual.packet (c.layout s) (c.N ^ 3) (c.target - 1 / c.N ^ 11),
      ∀ i, ‖(g (A (s,i)) : ℂ) - Y i‖ ≤ (2 : ℝ) ^ (-Q)

end Scene

def Impossibility : Prop := ∀ c : Scene, c.Pair → False

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine
