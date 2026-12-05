module

public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

/-!
# Differentiating representations

* `SmoothGroupHom.hasFDerivAt_expGL`, `SmoothGroupHom.hasDerivAt_expGL`: differentiate in exponential directions.
* `SmoothGroupHom.dLie_link`, `SmoothGroupHom.dLie_link₂`: linear / bilinear equivariance implies infinitesimal
  equivariance.
* Formulas for `dLie` of the constructions from `OAI.Yamabe.Manifolds.SmoothGroupHom.Representation`.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.SmoothGroupHom

open scoped Yamabe.NormedInstances

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (ρ : G →G E ≃L[ℝ] E) (σ : G →G F ≃L[ℝ] F) (τ : G →G H ≃L[ℝ] H)

/-- The Lie differential differentiates a representation in exponential coordinates. -/
theorem hasFDerivAt_expGL :
    HasFDerivAt (fun y => (ρ (Lie.exp G y) : E →L[ℝ] E)) ρ.dLie 0 := by
  let L : Lie G →L[ℝ] E →L[ℝ] E := ρ.dLie
  have de : HasFDerivAt NormedSpace.exp (1 : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  simp only [ρ.map_exp, Lie.exp_gl]
  exact de.comp 0 L.hasFDerivAt

theorem hasDerivAt_expGL (x : Lie G) :
    HasDerivAt (fun t : ℝ => (ρ (Lie.exp G (t • x)) : E →L[ℝ] E)) (ρ.dLie x) 0 := by
  have d : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const x
  exact ρ.hasFDerivAt_expGL.comp_hasDerivAt_of_eq _ d (zero_smul _ _).symm

theorem hasDerivAt_expGL_apply (x : Lie G) (u : E) :
    HasDerivAt (fun t : ℝ => ρ (Lie.exp G (t • x)) u) (ρ.dLie x u) 0 :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt _ (ρ.hasDerivAt_expGL x)

/-- A continuous linear intertwiner of representations also intertwines the differentials. -/
theorem dLie_link (L : E →L[ℝ] F) (h : ∀ g u, L (ρ g u) = σ g (L u))
    (x : Lie G) (u : E) : σ.dLie x (L u) = L (ρ.dLie x u) := by
  apply (σ.hasDerivAt_expGL_apply x (L u)).unique
  simp only [← h]
  exact L.hasFDerivAt.comp_hasDerivAt _ (ρ.hasDerivAt_expGL_apply x u)

/-- An equivariant bilinear operation satisfies Leibniz's rule. -/
theorem dLie_link₂ (b : E →L[ℝ] F →L[ℝ] H)
    (h : ∀ g u v, b (ρ g u) (σ g v) = τ g (b u v)) (x : Lie G) (u : E) (v : F) :
    τ.dLie x (b u v) = b (ρ.dLie x u) v + b u (σ.dLie x v) := by
  apply (τ.hasDerivAt_expGL_apply x (b u v)).unique
  simp only [← h]
  have := (b.hasFDerivAt.comp_hasDerivAt _ (ρ.hasDerivAt_expGL_apply x u)).clm_apply
    (σ.hasDerivAt_expGL_apply x v)
  simp only [Function.comp_apply, zero_smul, Lie.exp_zero, map_one] at this
  exact this

@[simp] theorem dLie_trivialGL :
    (trivialGL G E).dLie = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change ((trivialGL G E).dLie x : E →L[ℝ] E) = 0
  exact ((trivialGL G E).hasDerivAt_expGL x).unique
    (hasDerivAt_const _ (1 : E →L[ℝ] E))

@[simp] theorem dLie_conjGL (e : E ≃L[ℝ] F) (x : Lie G) (v : F) :
    (ρ.conjGL e).dLie x v = e (ρ.dLie x (e.symm v)) := by
  have h g u : e (ρ g u) = ρ.conjGL e g (e u) := by
    rw [conjGL_apply_apply, e.symm_apply_apply]
  have hh (u : E) : (ρ.conjGL e).dLie x (e u) = e (ρ.dLie x u) :=
    dLie_link ρ (ρ.conjGL e) (e : E →L[ℝ] F) h x u
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [hh, e.symm_apply_apply]

@[simp] theorem dLie_prodGL (x : Lie G) (w : E × F) :
    (ρ.prodGL σ).dLie x w = (ρ.dLie x w.1, σ.dLie x w.2) := by
  apply Prod.ext
  · exact (dLie_link (ρ.prodGL σ) ρ (ContinuousLinearMap.fst ℝ E F) (fun _ _ => rfl) x w).symm
  · exact (dLie_link (ρ.prodGL σ) σ (ContinuousLinearMap.snd ℝ E F) (fun _ _ => rfl) x w).symm

@[simp] theorem dLie_arrowGL (x : Lie G) (T : E →L[ℝ] F) (u : E) :
    (ρ.arrowGL σ).dLie x T u = σ.dLie x (T u) - T (ρ.dLie x u) := by
  apply (eq_sub_iff_add_eq).mpr
  refine (dLie_link₂ (ρ.arrowGL σ) ρ σ
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) ?_ x T u).symm
  intro g A v
  change ρ.arrowGL σ g A (ρ g v) = σ g (A v)
  rw [arrowGL_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

@[simp] theorem dLie_piGL {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    (ν : ∀ i, G →G V i ≃L[ℝ] V i)
    (x : Lie G) (u : ∀ i, V i) (i : ι) :
    (piGL ν).dLie x u i = (ν i).dLie x (u i) :=
  (dLie_link (piGL ν) (ν i) (ContinuousLinearMap.proj i) (fun _ _ => rfl) x u).symm

end Yamabe.Manifolds.SmoothGroupHom

end

end

end OAI
