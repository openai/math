module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups Matrix Arith.Local Deep
open CategoryTheory AlgebraicGeometry Cell

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Crystalline goodness at one embedding inducing a place; description of `crLocal`. -/
structure CrystalData (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p) : Prop where
  unram : localField K ι ≤ Arith.Local.unram p
  crystalline : X.Crystalline p ι
  unit : IsUnit (X.pci p ι)
  frame : (X.pci p ι).map (BC p).val = ((X.ppD p ι)⁻¹).val
  invariant (v) : X.cInvariant p ι v ↔ ∃ a, v = X.pci p ι *ᵥ (BC.scalar unram ∘ a)
  frob (a) : (BC.φ ^ resDeg K ι) ∘ (X.pci p ι *ᵥ (BC.scalar unram ∘ a)) =
    X.pci p ι *ᵥ (BC.scalar unram ∘ (X.crLocal p ι *ᵥ a))

def HasTrace (X : Sys K n) : Prop :=
  X.IsDeRham ∧ ∃ S : Finset Nat.Primes,
    (∀ p ∉ S, X.GoodEtaleAt p ∧ ∀ ι, CrystalData X p ι) ∧
    ∀ C : Matrix n n ℚ, (∀ g ∈ X.group,
      C.map (algebraMap ℚ ℂ) * g.val = g.val * C.map (algebraMap ℚ ℂ)) →
    ∃ D : Matrix n n K,
      D.map (algebraMap K ℂ) = X.dR X (C.map (algebraMap ℚ ℂ)) ∧
      ∀ p ∉ S, ∀ ι : qbar →+* Qpbar p, ∃ r : ℚ,
        ∀ κ : qbar →+* Qpbar p, SamePlace K ι κ →
          (D.map (toLocal K κ) * X.crLocal p κ).trace = r ∧
          ∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K κ σ →
            (C.map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ σ).val).trace = r

variable {m : Type} [DecidableEq m] [Fintype m]

/-- A kernel realization in geometric systems. We test the image
equalities over ℂ; the maps are realization morphisms. -/
def HasKernel (pp : PP) (X : Sys K n) (Y : Sys K m) (B D : Matrix m n ℂ) : Prop :=
  Geometric pp K X ∧ Geometric pp K Y ∧ X.IsHom Y B ∧ X.dR Y B = D ∧
  ∃ (l : FI) (W : Sys K l), Geometric pp K W ∧
    ∃ i, W.IsHom X i ∧ Function.Injective i.mulVec ∧
      i.mulVecLin.range = B.mulVecLin.ker ∧
      (W.dR X i).mulVecLin.range = D.mulVecLin.ker

/-- Trace theorem for all geometric spaces over number fields.

Includes the sums over ℚ from (M-kernel): here also explicit coverage
of kernels of pullback (thus in particular at K = ℚ), sums, twists,
and extension of K. -/
structure Claims (pp : PP) : Prop where
  trace {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : FI} {X : Sys K n} (hx : Geometric pp K X) : HasTrace X
  kernel {K : IntermediateField ℚ ℂ} [NumberField K]
    {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K)
    {A B : Cell (SchFT k)} {i : ℤ} (f : B ⟶ A)
    {n m : FI} (a : A.Frames s i n) (b : B.Frames s i m) :
    HasKernel pp (a.sys pp K) (b.sys pp K)
      (pullMat s f a.b b.b) (LinearMap.toMatrixOver s a.d b.d (pullD i f))
  sum {K : IntermediateField ℚ ℂ} [NumberField K]
    {n m : FI} {X : Sys K n} {Y : Sys K m} :
    Geometric pp K X → Geometric pp K Y → Geometric pp K (X.sum Y)
  twist {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : FI} {X : Sys K n} (d : ℤ) :
    Geometric pp K X → Geometric pp K (X.tateTwist (tateSys.base bot_le) d)
  base {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {n : FI} {X : Sys K n} (h : K ≤ L) :
    Geometric pp K X → Geometric pp L (X.base h)

end OAI.NumberTheory.Transcendence.MumfordTate.F
