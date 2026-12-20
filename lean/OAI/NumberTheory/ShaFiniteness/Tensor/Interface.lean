module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Block
public import OAI.NumberTheory.ShaFiniteness.Tensor.Tree
public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import OAI.NumberTheory.ShaFiniteness.Ops.Space
public import OAI.NumberTheory.ShaFiniteness.Flags.Ch
public import OAI.NumberTheory.ShaFiniteness.Scale

/-!
# Tensorization interface

For a site (the part of a model seen in operations), `TensorModel` records a
system of independent blocks of flags containing the meter and relevant prices,
and a homogeneous mean with the product identity for chambers. The mean is
defined for *all* entries of the site, not only cheap ones.

Tensorization will choose a model, tensor structure for its site, and give
approximability by blends of actual prices with control of a given fee bill
(testing goodness at each scale).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure TensorModel (s : Site w B) where
  block : BlockSystem s.L
  /-- `Φ`. -/
  phi : (V → s.X) → s.X
  law : PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : phi (fun v => dil r (x v)) = dil r (phi x)
  /-- Chambers and both prices respect block support. -/
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  /-- For convenience; also a consequence of `ch_on`. -/
  tensor : s.meter.Tensor

/-- Actual price at scale `scale q`, rescaled to the original units. -/
def Ops.Site.leaf (s : Site w B) (x : V → s.X) (q : ℚ) : s.X :=
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

/-- Approximation property (single-tuple form for assembly). -/
def TensorModel.Approx {s : Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    dist (t.eval (s.leaf x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

universe u

class Tensorization : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → Site w B} (space : Space s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill

end OAI.NumberTheory.ShaFiniteness
