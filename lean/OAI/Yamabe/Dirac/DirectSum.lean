module
public import OAI.Yamabe.Dirac.DirectSumDef
public import OAI.Yamabe.Dirac.LeviCivitaDef
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Dirac.LowerOrderTerms
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Intertwiners and direct sums of Dirac operators
-/

public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Dirac
open Yamabe.Manifolds

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S₁ T₁ S₂ T₂ : Type}
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup T₁] [NormedSpace ℝ T₁] [FiniteDimensional ℝ T₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [NormedAddCommGroup T₂] [NormedSpace ℝ T₂] [FiniteDimensional ℝ T₂]
  {r : K →G (E ≃L[ℝ] E)}

section

variable {X F : Type} [TopologicalSpace X] [Space X] [Model X F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel X 1]
    {P : Bundle X K} {s : Set X} {x : X}

omit [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] [FiniteDimensional ℝ F] in
private theorem diff_post (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (f : S₁ →L[ℝ] S₂) {v : X → S₁} (hv : SmoothWithin 1 v s x) :
    diffWithin (fun y => f (v y)) s x = f ∘L diffWithin v s x :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx)
    (f.hasFDerivAt.comp_hasFDerivWithinAt _ hv.hasFDerivWithinAt_inChart)

section

variable {ρ₁ : K →G (S₁ ≃L[ℝ] S₁)} {ρ₂ : K →G (S₂ ≃L[ℝ] S₂)}

omit [FiniteDimensional ℝ F] in
/-- Covariant derivatives on associated bundles are natural. -/
private theorem covDW_intertwine (f : S₁ →L[ℝ] S₂)
    (h : ∀ k u, f (ρ₁ k u) = ρ₂ k (f u))
    (A : Connection X K) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v : X → S₁} (hv : (P.push ρ₁).SmoothSectionWithin 1 v s x) (e : F) :
    f ((P.push ρ₁).covariantDerivativeWithin (Connection.push ρ₁ A) v s x e) =
      (P.push ρ₂).covariantDerivativeWithin (Connection.push ρ₂ A) (fun y => f (v y)) s x e := by
  have hv' : (fun y => ((P.push ρ₂).frame x y).symm (f (v y))) =
      (fun y => f (((P.push ρ₁).frame x y).symm (v y))) := by
    funext y
    have hy := h (P.frame x y)⁻¹ (v y)
    rw [map_inv, map_inv] at hy
    exact hy.symm
  unfold Bundle.covariantDerivativeWithin
  rw [hv', diff_post hx hs f hv, add_apply, map_add, add_apply]
  exact congrArg (_ + ·) (ρ₁.dLie_link ρ₂ f h (A x e) (v x)).symm

end

omit [FiniteDimensional ℝ T₁] [FiniteDimensional ℝ T₂] [FiniteDimensional ℝ F] in
/-- Intertwining the representations and symbols suffices to intertwine
the differential operators. -/
theorem operatorWithin_intertwine
    {ρ₁ : K →G (S₁ ≃L[ℝ] S₁)} {ρ₂ : K →G (S₂ ≃L[ℝ] S₂)}
    {σ₁ : E →L[ℝ] S₁ →L[ℝ] T₁} {σ₂ : E →L[ℝ] S₂ →L[ℝ] T₂}
    (f : S₁ →L[ℝ] S₂) (g : T₁ →L[ℝ] T₂)
    (hρ : ∀ k u, f (ρ₁ k u) = ρ₂ k (f u))
    (hσ : ∀ e u, g (σ₁ e u) = σ₂ e (f u))
    (θ : Solder X E) (A : Connection X K)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v : X → S₁} (hv : (P.push ρ₁).SmoothSectionWithin 1 v s x) :
    g (operatorWithin σ₁ θ ρ₁ P A v s x) =
      operatorWithin σ₂ θ ρ₂ P A (fun y => f (v y)) s x := by
  let b := stdOrthonormalBasis ℝ E
  rw [operatorWithin_apply b, operatorWithin_apply b, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hσ, covDW_intertwine f hρ A hx hs hv]

omit [FiniteDimensional ℝ T₁] [FiniteDimensional ℝ T₂] [FiniteDimensional ℝ F] in
private theorem sumSym_operatorWithin
    (ρ₁ : K →G (S₁ ≃L[ℝ] S₁)) (ρ₂ : K →G (S₂ ≃L[ℝ] S₂))
    (σ₁ : E →L[ℝ] S₁ →L[ℝ] T₁) (σ₂ : E →L[ℝ] S₂ →L[ℝ] T₂)
    (θ : Solder X E) (A : Connection X K)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v : X → S₁ × S₂} (hv : (P.push (ρ₁.prodGL ρ₂)).SmoothSectionWithin 1 v s x) :
    operatorWithin (sumSym σ₁ σ₂) θ (ρ₁.prodGL ρ₂) P A v s x =
      (operatorWithin σ₁ θ ρ₁ P A (fun y => (v y).1) s x, operatorWithin σ₂ θ ρ₂ P A (fun y => (v y).2) s x) := by
  apply Prod.ext
  · exact operatorWithin_intertwine (ρ₂ := ρ₁) (σ₁ := sumSym σ₁ σ₂) (σ₂ := σ₁)
      (.fst ℝ S₁ S₂) (.fst ℝ T₁ T₂) (fun _ _ => rfl) (fun _ _ => rfl) θ A hx hs hv
  · exact operatorWithin_intertwine (ρ₂ := ρ₂) (σ₁ := sumSym σ₁ σ₂) (σ₂ := σ₂)
      (.snd ℝ S₁ S₂) (.snd ℝ T₁ T₂) (fun _ _ => rfl) (fun _ _ => rfl) θ A hx hs hv

omit [FiniteDimensional ℝ T₁] [FiniteDimensional ℝ T₂] [FiniteDimensional ℝ F] in
theorem CliffordAction.prod_operatorWithin (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂)
    (θ : Solder X E) (A : Connection X K)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v : X → S₁ × S₂} (hv : (P.push (a.prod b).ρ).SmoothSectionWithin 1 v s x) :
    (a.prod b).operatorWithin θ P A v s x =
      (a.operatorWithin θ P A (fun y => (v y).1) s x, b.operatorWithin θ P A (fun y => (v y).2) s x) :=
  sumSym_operatorWithin a.ρ b.ρ a.σ b.σ θ A hx hs hv

omit [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] [FiniteDimensional ℝ F] in
theorem CliffordAction.prod_oppositeWithin (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂)
    (θ : Solder X E) (A : Connection X K)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v : X → T₁ × T₂} (hv : (P.push (a.prod b).τ).SmoothSectionWithin 1 v s x) :
    (a.prod b).oppositeWithin θ P A v s x =
      (a.oppositeWithin θ P A (fun y => (v y).1) s x, b.oppositeWithin θ P A (fun y => (v y).2) s x) :=
  sumSym_operatorWithin a.τ b.τ a.ς b.ς θ A hx hs hv

end

omit [FiniteDimensional ℝ T₁] [FiniteDimensional ℝ T₂] in
private theorem curvatureTerm_intertwine (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂)
    (f : S₁ →L[ℝ] S₂) (g : T₁ →L[ℝ] T₂)
    (hρ : ∀ k u, f (a.ρ k u) = b.ρ k (f u))
    (hσ : ∀ e u, g (a.σ e u) = b.σ e (f u))
    (hς : ∀ e v, f (a.ς e v) = b.ς e (g v))
    (F : Alternating E (Lie K) 2) (u : S₁) :
    f (a.curvatureTerm F u) = b.curvatureTerm F (f u) := by
  let e := stdOrthonormalBasis ℝ E
  unfold CliffordAction.curvatureTerm
  rw [curvatureTerm_apply e, curvatureTerm_apply e, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hς, hσ, ← a.ρ.dLie_link b.ρ f hρ]

omit [FiniteDimensional ℝ T₁] [FiniteDimensional ℝ T₂] in
theorem CliffordAction.prod_curvatureTerm (a : CliffordAction r S₁ T₁) (b : CliffordAction r S₂ T₂)
    (F : Alternating E (Lie K) 2) (u : S₁ × S₂) :
    (a.prod b).curvatureTerm F u = (a.curvatureTerm F u.1, b.curvatureTerm F u.2) :=
  Prod.ext
    (curvatureTerm_intertwine (a.prod b) a (.fst ..) (.fst ..)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) F u)
    (curvatureTerm_intertwine (a.prod b) b (.snd ..) (.snd ..)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) F u)

end Yamabe.Dirac

end
end
end OAI
