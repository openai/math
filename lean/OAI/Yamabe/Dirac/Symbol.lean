module
public import OAI.Yamabe.Manifolds.Gram.Forms
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts

namespace OAI

/-!
# Equivariant chiral symbols

This file defines **algebraic data only** on model fibers: two representations
and an equivariant symbol. Optional metric adjoint data and Clifford relations
lead to `CliffordAction` and `CliffordPair`, convenient for equivariant elliptic operators.
Intended setting: finite-dimensional spaces throughout (but not required
for these definitions).
-/

@[expose] public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The rotation action is orthogonal and the symbol σ is equivariant.
Here `rot`, `ρ`, `τ` are representations on rotation space E (frame or
solder space), source S and target T, respectively. -/
structure EquivariantSymbol (rot : K →G (E ≃L[ℝ] E))
    (ρ : K →G (S ≃L[ℝ] S)) (τ : K →G (T ≃L[ℝ] T)) (σ : E →L[ℝ] S →L[ℝ] T) : Prop where
  orth (k) (e f : E) : ⟪rot k e, rot k f⟫ = ⟪e, f⟫
  equiv (k) (e) (u) : σ (rot k e) (ρ k u) = τ k (σ e u)

/-- One side of the Clifford identity (useful also for nonsquare σ). -/
def Clifford (σ : E →L[ℝ] S →L[ℝ] T) (ς : E →L[ℝ] T →L[ℝ] S) : Prop :=
  ∀ e u, ς e (σ e u) = -(‖e‖ ^ 2 • u)

/-- Adjoint symbol package, without Clifford law. -/
structure AdjointSymbols (rot : K →G (E ≃L[ℝ] E))
    (ρ : K →G (S ≃L[ℝ] S)) (τ : K →G (T ≃L[ℝ] T))
    (σ : E →L[ℝ] S →L[ℝ] T) (ς : E →L[ℝ] T →L[ℝ] S) (g : Gram S) (h : Gram T) : Prop
    extends EquivariantSymbol rot ρ τ σ where
  sym' : EquivariantSymbol rot τ ρ ς
  gram : IsGram g
  gram' : IsGram h
  iso (k) (u v) : g (ρ k u) (ρ k v) = g u v
  iso' (k) (u v) : h (τ k u) (τ k v) = h u v
  skew (e) (u) (v) : h (σ e u) v = -g u (ς e v)

/-- Possibly nonsquare Clifford symbol package. -/
structure CliffordAction (rot : K →G (E ≃L[ℝ] E)) (S T : Type)
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] where
  ρ : K →G (S ≃L[ℝ] S)
  τ : K →G (T ≃L[ℝ] T)
  σ : E →L[ℝ] S →L[ℝ] T
  ς : E →L[ℝ] T →L[ℝ] S
  g : Gram S
  h : Gram T
  adj : AdjointSymbols rot ρ τ σ ς g h
  cliff : Clifford σ ς

/-- Two-sided Clifford symbol package. -/
structure CliffordPair (rot : K →G (E ≃L[ℝ] E)) (S T : Type)
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    extends CliffordAction rot S T where
  cliff' : Clifford ς σ

variable
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)}
  {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {ς : E →L[ℝ] T →L[ℝ] S}

variable {g : Gram S} {h : Gram T}

lemma AdjointSymbols.flip (a : AdjointSymbols rot ρ τ σ ς g h) : AdjointSymbols rot τ ρ ς σ h g where
  toEquivariantSymbol := a.sym'
  sym' := a.toEquivariantSymbol
  gram := a.gram'
  gram' := a.gram
  iso := a.iso'
  iso' := a.iso
  skew e v u := by rw [a.gram.symm, a.gram'.symm, a.skew, neg_neg]

lemma CliffordAction.sym (r : CliffordAction rot S T) : EquivariantSymbol rot r.ρ r.τ r.σ :=
  r.adj.toEquivariantSymbol

lemma CliffordAction.sym' (r : CliffordAction rot S T) : EquivariantSymbol rot r.τ r.ρ r.ς :=
  r.adj.sym'

/-- The other chirality. -/
@[implicit_reducible]
def CliffordPair.flip (r : CliffordPair rot S T) : CliffordPair rot T S where
  ρ := r.τ
  τ := r.ρ
  σ := r.ς
  ς := r.σ
  g := r.h
  h := r.g
  adj := r.adj.flip
  cliff := r.cliff'
  cliff' := r.cliff

@[simp] lemma CliffordPair.flip_flip (r : CliffordPair rot S T) : r.flip.flip = r := rfl

@[simp] lemma CliffordPair.flip_ρ (r : CliffordPair rot S T) : r.flip.ρ = r.τ := rfl
@[simp] lemma CliffordPair.flip_τ (r : CliffordPair rot S T) : r.flip.τ = r.ρ := rfl
@[simp] lemma CliffordPair.flip_σ (r : CliffordPair rot S T) : r.flip.σ = r.ς := rfl
@[simp] lemma CliffordPair.flip_ς (r : CliffordPair rot S T) : r.flip.ς = r.σ := rfl
@[simp] lemma CliffordPair.flip_g (r : CliffordPair rot S T) : r.flip.g = r.h := rfl
@[simp] lemma CliffordPair.flip_h (r : CliffordPair rot S T) : r.flip.h = r.g := rfl

open ContinuousLinearMap

/-- Symbol-trace contraction, e.g. `cntr σ a = ∑ i, σ (b i) (a (b i))`
in an orthonormal basis of E. -/
@[irreducible] def contractSymbol (σ : E →L[ℝ] S →L[ℝ] T) : (E →L[ℝ] S) →L[ℝ] T :=
  (Gram.std E).trace ∘L (σ.precompR E).flip

/-- Symbol contraction on forms on a different space F, precomposing
with the inverse solder. -/
@[irreducible] def contract (σ : E →L[ℝ] S →L[ℝ] T) (θ : F →L[ℝ] E) :
    (F →L[ℝ] S) →L[ℝ] T :=
  contractSymbol σ ∘L (compL ℝ E F S).flip θ.inverse

lemma contract_apply (σ : E →L[ℝ] S →L[ℝ] T) (θ : F →L[ℝ] E) (a : F →L[ℝ] S) :
    contract σ θ a = contractSymbol σ (a ∘L θ.inverse) := by
  unfold contract
  rfl

end Yamabe.Dirac

end

end

end OAI
