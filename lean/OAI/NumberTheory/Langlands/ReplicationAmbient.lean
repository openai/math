module

public import OAI.NumberTheory.Langlands.Mark.Action
public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Ambient nominal CAT(0) space

Input to the stabilization construction in Paper 9 SW-R1, for generic or
local geometry. **Centered**. One complete space containing states
supported on any finite set of marker wires, and perhaps other points
(empty support not assumed trivial; we will deduce this). The product
axioms are needed only on points with finite marker supports. We do
*not* assume heat splitting: stabilization will take a parallel locus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

/-- A finite set of marker wires. -/
structure IsReg (s : Set Wire) : Prop where
  finite : s.Finite
  marker : ∀ w ∈ s, IsMarker w.tag

/-- Supported on a finite marker register. -/
def On {X : Type*} [SMul Sym X] [SMul Circuit X] (s : Set Wire) (x : X) : Prop :=
  IsReg s ∧ Holds s x

end OAI.NumberTheory.Langlands.Mark

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet Mark

/-- Operations in an ambient system. Consumer assumes separately:
`MetricSpace X`, `Zero X`, `CAT0 X`, `CompleteSpace X`,
`MulAction Sym X`, `MulAction Circuit X`, `Mark.Compatible X`. -/
structure Ambient (X : Type) where
  tensor : X → X → X
  line : Set Wire → ℝ → X

namespace Ambient

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]

structure Law (M : Ambient X) : Prop where
  zero_sym (g : Sym) : g • (0 : X) = 0
  zero_circuit (c : Circuit) : c • (0 : X) = 0
  dist_sym (g : Sym) (x y : X) : dist (g • x) (g • y) = dist x y
  dist_circuit (c : Circuit) (x y : X) : dist (c • x) (c • y) = dist x y
  tensor_on {s t x y} : On s x → On t y → Disjoint s t →
    On (s ∪ t) (M.tensor x y)
  tensor_zero {s x} : On s x → M.tensor x 0 = x
  tensor_comm {s t x y} : On s x → On t y → Disjoint s t → M.tensor x y = M.tensor y x
  tensor_assoc {s t u x y z} : On s x → On t y → On u z →
    Disjoint s t → Disjoint s u → Disjoint t u →
    M.tensor (M.tensor x y) z = M.tensor x (M.tensor y z)
  tensor_circuit {s t x y} (c : Circuit) : On s x → On t y → Disjoint s t → Moves s c →
    c • M.tensor x y = M.tensor (c • x) y
  dist_tensor {s t x x' y y'} : On s x → On s x' → On t y → On t y' → Disjoint s t →
    dist (M.tensor x y) (M.tensor x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  line_on {s} (a : ℝ) : IsReg s → On s (M.line s a)
  line_zero {s} : IsReg s → M.line s 0 = 0
  dist_line {s} (a b : ℝ) : IsReg s →
    dist (M.line s a) (M.line s b) = |a - b| * dist (M.line s 1) 0
  line_tensor {s t} (a : ℝ) : IsReg s → IsReg t → Disjoint s t →
    M.line (s ∪ t) a = M.tensor (M.line s a) (M.line t a)
  control {s t} (c : Circuit) {a b : ℝ} :
    IsReg s → IsReg t → Disjoint s t →
    Moves (s ∪ t) c → (∀ q, Agree s (c q) q) → b ≤ a →
    c • M.tensor (M.line s a) (M.line t b) = M.tensor (M.line s a) (M.line t b)

/-- Parallel locus to this register's total heat line, expressed by
metric equalities. -/
def Parallel (M : Ambient X) (s : Set Wire) (x : X) : Prop :=
  ∀ a : ℝ, pairing x (M.line s a) + pairing x (M.line s (-a)) = 0

end Ambient
end OAI.NumberTheory.Langlands.BlochKato
