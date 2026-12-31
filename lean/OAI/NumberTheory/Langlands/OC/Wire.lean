module

public import OAI.NumberTheory.Langlands.OC.Mat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Ports

/-!
# Ordinary space wires and slots

A `Wire` is a bracketed list of spaces. Attach times to get
`Slots`. The evaluators into a category with directed prices are
arranged to preserve tensor constructors definitionally.

Part of Paper 1 Measurements §§40–44.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac NNReal
open ArithmeticIntersections.Measurements.Directed

/-- A bracketed list of spaces. -/
structure Wire (s : Scale) where
  shape : Shape
  lab : shape.pos → Space s

variable {s : Scale} {C : Ac.{0}} [Tensor C]

namespace Wire

abbrev one : Wire s := ⟨.one, Empty.elim⟩

abbrev leaf (X : Space s) : Wire s := ⟨.leaf, fun _ ↦ X⟩

abbrev pair (X Y : Wire s) : Wire s :=
  ⟨.pair X.shape Y.shape, Sum.rec (motive := fun _ ↦ Space s) X.lab Y.lab⟩

abbrev pos (X : Wire s) := X.shape.pos

abbrev space (X : Wire s) := X.shape.fold (.unit s) (·.tensor ·) X.lab

abbrev objects (X : Wire s) (atom : Space s → C) : X.pos → C :=
  Ports.vectors X.shape (atom <| X.lab ·)

abbrev obj (X : Wire s) (atom : Space s → C) : C :=
  X.shape.eval (X.objects atom)

omit [Tensor C] in
theorem objects_apply (X : Wire s) (atom : Space s → C) (j : X.pos) :
    X.objects atom j = atom (X.lab j) :=
  congrFun (Ports.vectors_eq ..) _

/-- Tuple indexing equivalence, computed via recursion over the shape. -/
def rowTuple (X : Wire s) (i : s.ι) :
    X.space.basis i ≃ ((j : X.pos) → (X.lab j).basis i) :=
  Shape.rec (motive := fun t => ∀ A : t.pos → Space s,
      (Wire.space ⟨t, A⟩).basis i ≃ ((j : t.pos) → (A j).basis i))
    (fun _ => Equiv.ofUnique ..)
    (fun A => (Equiv.funUnique Unit ((A ()).basis i)).symm)
    (fun _ _ l r A =>
      (Equiv.prodCongr (l (fun j => A (.inl j))) (r (fun j => A (.inr j)))).trans
        (Equiv.sumPiEquivProdPi (fun j => (A j).basis i)).symm)
    X.shape X.lab

end Wire

/-- A wire with port times assigned to each leaf. -/
structure Slots (s : Scale) where
  wire : Wire s
  time : wire.pos → ℝ

namespace Slots

abbrev one : Slots s := ⟨.one, Empty.elim⟩
abbrev leaf (X : Space s) (t : ℝ) : Slots s := ⟨.leaf X, fun _ ↦ t⟩
abbrev pair (A B : Slots s) : Slots s :=
  ⟨.pair A.wire B.wire, Sum.rec (motive := fun _ ↦ ℝ) A.time B.time⟩

abbrev ports (A : Slots s) (atom : Space s → C) (c : ℝ≥0 := 0) : Ports C :=
  ⟨A.wire.shape, A.wire.objects atom, A.time, Ports.vectors A.wire.shape (fun _ ↦ c)⟩

end Slots

end OAI.NumberTheory.Langlands.OC
