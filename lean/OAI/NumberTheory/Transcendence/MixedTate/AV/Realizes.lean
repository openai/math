module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lambda
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Framing 1-motives

Definitions as in Paper 2, 02-systems (with the Hodge-torus sign
convention of `Groups.Hodge`). We describe concrete realizations of
1-motives over qbar as systems (`HSys`). A system models the
realization if, for a frame:

* The torus action is the Deligne splitting in the Betti coordinates.
* Its period matrix gives comparison as specified: the de Rham vector
  lifting a Betti vector is a logarithm of the appropriate point in
  the universal vector extension.

Analogous (simpler) definition directly for abelian varieties, using
a `Mark` to frame the lattice.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Matrix Module
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

open Groups

abbrev AGp.qbarPt : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

namespace OneMotive

open AGp

variable (M : OneMotive qbar)

/-- Integral Betti lattice. -/
abbrev Lattice := M.G.Lambda M.u qbarPt

/-- Rational Betti space. -/
abbrev Betti := ℚ ⊗[ℤ] M.Lattice

/-- Second projection, or "log". -/
def periodQ : M.Betti →ₗ[ℚ] M.G.Lie qbarPt :=
  (Lambda.logLinear ..).liftBaseChange ℚ

@[simp] lemma periodQ_tmul (q : ℚ) (x : M.Lattice) :
    M.periodQ (q ⊗ₜ x) = q • x.log := rfl

/-- A frame for a 1-motive: universal vector extension over qbar, Betti
coordinates and de Rham basis. -/
structure Frame (n : Type) where
  E : M.VecExt
  univ : E.Universal
  B : M.Betti ≃ₗ[ℚ] (n → ℚ)
  D : Basis n qbar E.total.ratLie

namespace Frame

variable {M} {n : Type} (f : M.Frame n)

/-- Complex Betti coordinates of integral vectors. -/
def vec : M.Lattice →ₗ[ℤ] (n → ℂ) :=
  ((LinearMap.piMap (fun _ => Algebra.linearMap ℚ ℂ)).comp
    f.B.toLinearMap).restrictScalars ℤ ∘ₗ TensorProduct.mk _ _ _ 1

lemma vec_apply (x : M.Lattice) (i : n) :
    f.vec x i = (f.B (1 ⊗ₜ x) i : ℂ) := rfl

variable [Fintype n]

/-- De Rham vector given coordinates in the de Rham basis. -/
def dr : (n → ℂ) ≃ₗ[ℂ] f.E.total.Lie qbarPt :=
  (extendBasis qbarPt f.D).equivFun.symm

/-- Weight filtration from integral steps. -/
def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  if 0 ≤ w then ⊤
  else if w = -1 then Submodule.span ℂ (f.vec '' {x | x.u = 0})
  else if w = -2 then
    Submodule.span ℂ (f.vec '' {x | x.u = 0 ∧ M.semi.p.d qbarPt x.log = 0})
  else ⊥

variable [DecidableEq n]

/-- Second projection in this Betti frame. -/
def period : (n → ℂ) →ₗ[ℂ] M.G.Lie qbarPt :=
  (Pi.basisFun ℂ n).constr ℂ (fun i => M.periodQ (f.B.symm (Pi.single i 1)))

/-- Hodge filtration with step zero given by kernel of period. -/
def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  if p < 0 then ⊤ else if p = 0 then LinearMap.ker f.period else ⊥

/-- A realization in this frame. -/
structure Model (X : HSys n) : Prop where
  action : X.T = hodgeAction f.W f.F
  proj (v : n → ℂ) : f.E.p.d qbarPt (f.dr (X.P.val *ᵥ v)) = f.period v
  exp (x : M.Lattice) :
    f.E.total.exp qbarPt (f.dr (X.P.val *ᵥ f.vec x)) =
      f.E.total.ratMap qbarPt (f.E.u x.u)

end Frame

/-- The system realizes the 1-motive using some frame. -/
def Realizes {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) : Prop :=
  ∃ f : M.Frame n, f.Model X

variable {M} in
lemma Frame.Model.realizes {n : Type} [DecidableEq n] [Fintype n] {f : M.Frame n}
    {X : HSys n} (h : f.Model X) : M.Realizes X := ⟨_,h⟩

end OneMotive

namespace AGp

variable (A : AGp (Sp qbar))

/-- A frame for an abelian variety: universal vector extension,
marking (providing Betti coordinates) and de Rham basis. -/
structure Frame (n : Type) where
  av : A.AbVar
  E : A.VecExt
  univ : E.Universal
  mark : A.Mark qbarPt n
  D : Basis n qbar E.total.ratLie

namespace Frame

variable {A} {n : Type} [DecidableEq n] [Fintype n] (f : A.Frame n)

def dr : (n → ℂ) ≃ₗ[ℂ] f.E.total.Lie qbarPt :=
  (extendBasis qbarPt f.D).equivFun.symm

def W (_ : A.Frame n) (w : ℤ) : Submodule ℂ (n → ℂ) :=
  if -1 ≤ w then ⊤ else ⊥

def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  if p < 0 then ⊤ else if p = 0 then LinearMap.ker f.mark.period else ⊥

structure Model (X : HSys n) : Prop where
  action : X.T = hodgeAction f.W f.F
  proj (v : n → ℂ) : f.E.p.d qbarPt (f.dr (X.P.val *ᵥ v)) = f.mark.period v
  mem (v : n → ℚ) : f.dr (X.P.val *ᵥ fun i => (v i : ℂ)) ∈ f.E.total.latticeQ qbarPt

end Frame

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The system realizes the abelian variety using some frame.
Implies `A.AbVar`. -/
def Realizes (X : HSys n) : Prop := ∃ f : A.Frame n, f.Model X

variable {A} {X : HSys n}

lemma Realizes.av (h : A.Realizes X) : A.AbVar := h.choose.av

lemma Frame.Model.realizes {f : A.Frame n} (h : f.Model X) : A.Realizes X := ⟨_,h⟩

end AGp

namespace MixedTate

/-- Systems given by 1-motives. -/
def OneMotivicGenerators : RSys.Pred qbar HT :=
  fun _ _ _ X => ∃ M : OneMotive qbar, M.Realizes X

/-- Generated by 1-motives, inside the comparison systems. -/
def IsOneMotivic : RSys.Pred qbar HT := OneMotivicGenerators.Generate

lemma IsOneMotivic.tensorClosed : IsOneMotivic.TensorClosed :=
  OneMotivicGenerators.tensorClosed_generate

end MixedTate

lemma OneMotive.Realizes.isOneMotivic {M : OneMotive qbar} {n : Type}
    [DecidableEq n] [Fintype n] {X : HSys n} (h : M.Realizes X) : MixedTate.IsOneMotivic X :=
  RSys.Pred.Generate.of ⟨_,h⟩

end OAI.NumberTheory.Transcendence
