module
public import OAI.Yamabe.Dirac.GreenFormula
public import OAI.Yamabe.Dirac.Families
public import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Dirac as a first-order operator
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Elliptic

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {ς : E →L[ℝ] T →L[ℝ] S}
  {P : Bundle X K} {A : Connection X K} {θ : Solder X E} {s : Set X} {x : X}
  [RegularModel X ⊤]

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
private lemma firstOrder_of_smooth (hP : P.Regular ⊤)
    (hs : ∀ {x u}, (P.push ρ).SmoothSectionAt ⊤ u x → (P.push τ).SmoothSectionAt ⊤ (operator σ θ ρ P A u) x) :
    FirstOrder (P.push ρ) (P.push τ) (operator σ θ ρ P A) (principalSymbol σ θ) where
  smooth := hs
  add hu hv := operatorWithin_add (mem_univ _) uniqueDiffOnLeaves_univ hu hv
  leibniz hf hu :=
    operatorWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ (Bundle.RegularWithin.self (hP _)) hf hu

omit [FiniteDimensional ℝ T] in
theorem EquivariantSymbol.firstOrder (he : EquivariantSymbol rot ρ τ σ)
    (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push rot) ⊤ θ)
    (hA : P.SmoothConnection ⊤ A) :
    FirstOrder (P.push ρ) (P.push τ) (operator σ θ ρ P A) (principalSymbol σ θ) := by
  refine firstOrder_of_smooth hP fun {x u} hu ↦ ?_
  exact he.vw_operatorWithin (n := ⊤) (mem_univ _) uniqueDiffOnLeaves_univ (hP x) (hθ x) (hA x) hu

omit [FiniteDimensional ℝ T] in
theorem EquivariantSymbol.firstOrderFamily (he : EquivariantSymbol rot ρ τ σ)
    {Z : Type} [TopologicalSpace Z] [Space Z]
    {θ : Z → Solder X E} {A : Z → Connection X K}
    (hP : P.Regular ⊤)
    (hθ : Solder.RegularFamily (P.push rot) ⊤ θ)
    (hA : P.ConnectionFamily ⊤ A) :
    FirstOrderFamily (P.push ρ) (P.push τ)
      (fun z ↦ operator σ (θ z) ρ P (A z)) (fun z ↦ principalSymbol σ (θ z)) := by
  have sm {z : Z} {x u} (hu : (P.push ρ).SmoothSectionAt ⊤ u x) :
      ((P.push τ).pull Prod.snd).SmoothSectionAt ⊤
        (fun y ↦ operator σ (θ y.1) ρ P (A y.1) u y.2) (z,x) :=
    he.vw_operatorWithin_family (mem_univ _) uniqueDiffOnLeaves_univ (hP x) (hθ z x) (hA z x)
      (v := fun _ ↦ u) (hu.pull smoothAt_snd)
  constructor
  · intro z _
    refine firstOrder_of_smooth hP fun {x u} hu ↦ ?_
    have h := Bundle.SmoothSectionAt.pull (p := fun y ↦ (z,y)) (y := x) (sm hu)
      (smoothAt_const.prodMk smoothAt_id)
    exact h
  · intro z _ x u hu
    rw [univ_prod_univ]
    exact sm hu

theorem AdjointSymbols.adjoint {g : Gram S} {h : Gram T}
    (ha : AdjointSymbols rot ρ τ σ ς g h)
    (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push rot) ⊤ θ)
    (hA : P.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible rot θ P A) :
    Adjoint θ.metric (P.push ρ) (P.push τ) (fun _ ↦ g) (fun _ ↦ h)
      (operator σ θ ρ P A) (principalSymbol σ θ) (operator ς θ τ P A) (principalSymbol ς θ) := by
  refine {
    hg := fun x ↦ rw_metric ha.orth (hθ x)
    hP := hP.push ρ
    hQ := hP.push τ
    hh := fun x ↦ Bundle.smoothFiberMetricWithin_of_invariant ha.gram
      (.of_forall fun y ↦ ha.iso (P.frame x y))
    hk := fun x ↦ Bundle.smoothFiberMetricWithin_of_invariant ha.gram'
      (.of_forall fun y ↦ ha.iso' (P.frame x y))
    op := EquivariantSymbol.firstOrder ha.toEquivariantSymbol hP hθ hA
    op' := EquivariantSymbol.firstOrder ha.sym' hP hθ hA
    green := ?_ }
  intro x u v hu hv
  symm
  have hθx : Solder.RegularWithin (P.push rot) 1 θ univ x :=
    ⟨Bundle.SmoothSectionWithin.of_le (hθ x).1 le_top, (hθ x).2⟩
  refine ha.green (mem_univ _) uniqueDiffOnLeaves_univ (Bundle.RegularWithin.of_le (hP x) le_top)
    hθx (hlc x) hu hv _ ?_
  intro y _ ξ
  rw [flux_eq (fun η ↦ current_flux σ h θ y η (u y) (v y)), current_flux]

omit [LieGroup K] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] [RegularModel X ⊤] in
theorem CliffordAction.principalSymbol_injective (r : CliffordAction rot S T)
    (hθ : Solder.Regular (P.push rot) ⊤ θ) :
    ∀ x ξ, ξ ≠ 0 → Function.Injective (r.principalSymbol θ x ξ) := by
  intro x ξ hξ
  exact r.cliff.principalSymbol_injective ((hθ x).2.self_of_nhdsWithin (mem_insert _ _)) hξ

omit [LieGroup K] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] [RegularModel X ⊤] in
theorem CliffordPair.principalSymbol_bij (r : CliffordPair rot S T)
    (hθ : Solder.Regular (P.push rot) ⊤ θ) :
    ∀ x ξ, ξ ≠ 0 → Function.Bijective (r.principalSymbol θ x ξ) := by
  intro x ξ hξ
  have hi := (hθ x).2.self_of_nhdsWithin (mem_insert _ _)
  exact ⟨r.cliff.principalSymbol_injective hi hξ, r.cliff'.principalSymbol_surj hi hξ⟩

end Yamabe.Dirac

end
end
end OAI
