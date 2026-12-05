module
public import OAI.Yamabe.Dirac.Symbol
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Manifolds.Gram.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

namespace OAI

/-! # Direct sums of Dirac representations -/

@[expose] public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Dirac
open Yamabe.Manifolds
open ContinuousLinearMap

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S₁ T₁ S₂ T₂ : Type}
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup T₁] [NormedSpace ℝ T₁] [FiniteDimensional ℝ T₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [NormedAddCommGroup T₂] [NormedSpace ℝ T₂] [FiniteDimensional ℝ T₂]
  {r : K →G (E ≃L[ℝ] E)}

def sumSym (σ₁ : E →L[ℝ] S₁ →L[ℝ] T₁) (σ₂ : E →L[ℝ] S₂ →L[ℝ] T₂) :
    E →L[ℝ] S₁ × S₂ →L[ℝ] T₁ × T₂ :=
  prodMapL ℝ S₁ T₁ S₂ T₂ ∘L σ₁.prod σ₂

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem sumSym_apply (σ₁ : E →L[ℝ] S₁ →L[ℝ] T₁) (σ₂ : E →L[ℝ] S₂ →L[ℝ] T₂)
    (e : E) (u) : sumSym σ₁ σ₂ e u = (σ₁ e u.1, σ₂ e u.2) := rfl

section

variable
  {ρ₁ : K →G (S₁ ≃L[ℝ] S₁)} {ρ₂ : K →G (S₂ ≃L[ℝ] S₂)}
  {τ₁ : K →G (T₁ ≃L[ℝ] T₁)} {τ₂ : K →G (T₂ ≃L[ℝ] T₂)}
  {σ₁ : E →L[ℝ] S₁ →L[ℝ] T₁} {σ₂ : E →L[ℝ] S₂ →L[ℝ] T₂}
  {ς₁ : E →L[ℝ] T₁ →L[ℝ] S₁} {ς₂ : E →L[ℝ] T₂ →L[ℝ] S₂}
  {g₁ : Gram S₁} {g₂ : Gram S₂} {h₁ : Gram T₁} {h₂ : Gram T₂}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem EquivariantSymbol.prod (h : EquivariantSymbol r ρ₁ τ₁ σ₁) (k : EquivariantSymbol r ρ₂ τ₂ σ₂) :
    EquivariantSymbol r (ρ₁.prodGL ρ₂) (τ₁.prodGL τ₂) (sumSym σ₁ σ₂) where
  orth := h.orth
  equiv a e u := Prod.ext (h.equiv a e u.1) (k.equiv a e u.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem Clifford.prod (h : Clifford σ₁ ς₁) (k : Clifford σ₂ ς₂) :
    Clifford (sumSym σ₁ σ₂) (sumSym ς₁ ς₂) := by
  intro e u
  exact Prod.ext (h e u.1) (k e u.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem AdjointSymbols.prod (a : AdjointSymbols r ρ₁ τ₁ σ₁ ς₁ g₁ h₁)
    (b : AdjointSymbols r ρ₂ τ₂ σ₂ ς₂ g₂ h₂) :
    AdjointSymbols r (ρ₁.prodGL ρ₂) (τ₁.prodGL τ₂) (sumSym σ₁ σ₂) (sumSym ς₁ ς₂)
      (g₁.cross g₂) (h₁.cross h₂) where
  toEquivariantSymbol := a.toEquivariantSymbol.prod b.toEquivariantSymbol
  sym' := a.sym'.prod b.sym'
  gram := a.gram.cross b.gram
  gram' := a.gram'.cross b.gram'
  iso k u v := congrArg₂ (· + ·) (a.iso k u.1 v.1) (b.iso k u.2 v.2)
  iso' k u v := congrArg₂ (· + ·) (a.iso' k u.1 v.1) (b.iso' k u.2 v.2)
  skew e u v := (congrArg₂ (· + ·) (a.skew e u.1 v.1) (b.skew e u.2 v.2)).trans (neg_add ..).symm

end

/-- The direct sum of two Dirac representations. -/
@[implicit_reducible]
def CliffordAction.prod (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂) :
    CliffordAction r (S₁ × S₂) (T₁ × T₂) where
  ρ := a.ρ.prodGL b.ρ
  τ := a.τ.prodGL b.τ
  σ := sumSym a.σ b.σ
  ς := sumSym a.ς b.ς
  g := a.g.cross b.g
  h := a.h.cross b.h
  adj := a.adj.prod b.adj
  cliff := a.cliff.prod b.cliff

@[implicit_reducible]
def CliffordPair.prod (a : CliffordPair r S₁ T₁) (b : CliffordPair r S₂ T₂) :
    CliffordPair r (S₁ × S₂) (T₁ × T₂) where
  toCliffordAction := a.toCliffordAction.prod b.toCliffordAction
  cliff' := a.cliff'.prod b.cliff'

section Projections

variable (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_ρ : (a.prod b).ρ = a.ρ.prodGL b.ρ := rfl
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_τ : (a.prod b).τ = a.τ.prodGL b.τ := rfl
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_σ : (a.prod b).σ = sumSym a.σ b.σ := rfl
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_ς : (a.prod b).ς = sumSym a.ς b.ς := rfl
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_g : (a.prod b).g = a.g.cross b.g := rfl
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_h : (a.prod b).h = a.h.cross b.h := rfl

end Projections

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordPair.prod_toCR1 (a : CliffordPair r S₁ T₁) (b : CliffordPair r S₂ T₂) :
    (a.prod b).toCliffordAction = a.toCliffordAction.prod b.toCliffordAction := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ T₁] [FiniteDimensional
    ℝ S₂] [FiniteDimensional ℝ T₂] in
theorem CliffordPair.prod_flip (a : CliffordPair r S₁ T₁) (b : CliffordPair r S₂ T₂) :
    (a.prod b).flip = a.flip.prod b.flip := rfl

end Yamabe.Dirac

end

end

end OAI
