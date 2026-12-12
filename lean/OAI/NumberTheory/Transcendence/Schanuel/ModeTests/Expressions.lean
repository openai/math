module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Arrays
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGenerator
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Layout
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic

/-! # The arithmetic expressions in mode coordinates (§K5)

`ModeExpr`: arrays built from snug wires wound by arithmetic gates,
lattice operations and shifts. A gate here is the `Winding.wind`
(nilpotent-shift) matrix at the indicated radius with sampled
coefficient embedding. The family over SelectedScales is essential; all
expression formation (including shifts, gate families and layouts)
is prescribed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

abbrev repeatVac [Sound] [HasCellAction] {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] (y : Cell W X) :=
  cellO W ((rack d).post _) ⊠ y

inductive ModeExpr [Sound] [HasCellAction] {p : Plan} (f : SelectedScales p) (w : Waist p) (X : Rack)
    (r : ℕ → ℝ) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    On f (Modes X width) → Prop where
  | sup {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊔ y i s)
  | inf {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊓ y i s)
  | shift {x} (hx : ModeExpr f w X r width x) (a : ℝ) :
      ModeExpr f w X r width (fun i s => ShiftedLattice.shift (x i s) a)
  | congr {x y} (hx : ModeExpr f w X r width x)
      (h : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
      ModeExpr f w X r width y
  | wire (x : On f (Modes X width))
      (L : Pairing.LayoutFamily X) (g : Pairing.Program X)
      (hs : Pairing.BoundedLayout p X L) (hu : Pairing.Usable w X g)
      (h : ∀ᶠ i in f.V, ∀ s,
        ∃ y : Cell (f.env i s) (X.post p (f.n i)),
          y.Play (fun b => .pulse (L (f.n i) b)) ∧
          Pushes (repeatVac (width (f.n i)) y) (x i s)
            (fun b => Winding.wind (r (f.n i)) (width (f.n i) b)
              (Pairing.PolyGate.conj (f.σ i s b) (g (f.n i) b)).val)) :
      ModeExpr f w X r width x

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
