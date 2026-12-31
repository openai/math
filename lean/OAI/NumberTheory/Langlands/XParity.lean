module

public import OAI.NumberTheory.Langlands.AntiHom.Parity
public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
public import OAI.NumberTheory.Langlands.QuaternionicBasic
public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Quaternionic symmetry of multiplicities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function Module InnerProductSpace Representation
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace FRep

open RepresentationTheory.Langlands

variable {X Y : FRep ℂ G}

omit [TopologicalSpace G] in
private lemma equiv_sc (e : X.Equiv Y) (g) :
    Semiconj e.toLinearEquiv (X.ρ g) (Y.ρ g) :=
  fun x => LinearMap.congr_fun (e.isIntertwining' g) x

theorem UNITARY.anti_dual (hX : X.UNITARY) (hY : X.dual.Iso Y) :
    ∃ c : X ≃ₗ⋆[ℂ] Y, ∀ g, Semiconj c (X.ρ g) (Y.ρ g) := by
  obtain ⟨U, ⟨e⟩⟩ := hX
  obtain ⟨f⟩ := hY
  let c : U.rep ≃ₗ⋆[ℂ] U.rep.dual :=
    (toDual ℂ U.Space).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  have hc (g) : Semiconj c (U.rep.ρ g) (U.rep.dual.ρ g) := fun x =>
    LinearMap.ext fun y => U.inner_act g x y
  let d := FRep.Equiv.dualMap e
  refine ⟨((e.toLinearEquiv.trans c).trans d.toLinearEquiv).trans f.toLinearEquiv, fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [equiv_sc e g x, hc g _, equiv_sc d g _, equiv_sc f g _]

theorem UNITARY.conjugation (hX : X.UNITARY) (B : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B x y = B y x) (hBi : Injective B)
    (hρ : ∀ g x y, B (X.ρ g x) (X.ρ g y) = B x y) :
    ∃ c : X ≃ₗ⋆[ℂ] X, Involutive c ∧ ∀ g, Function.Commute c (X.ρ g) := by
  obtain ⟨U, ⟨e⟩⟩ := hX
  let f : X ≃ₗ[ℂ] U.Space := e.toLinearEquiv
  have hf g : Semiconj f (X.ρ g) (U.act g) := equiv_sc e g
  have hs g : Semiconj f.symm (U.act g) (X.ρ g) := equiv_sc e.symm g
  let D := B.compl₁₂ f.symm.toLinearMap f.symm.toLinearMap
  have hi : Injective D := by
    intro x y h
    refine f.symm.injective (hBi (LinearMap.ext fun z => ?_))
    obtain ⟨z, rfl⟩ := f.symm.surjective z
    exact LinearMap.congr_fun h z
  have hu g x y : D (U.act g x) (U.act g y) = D x y := by
    change B (f.symm _) (f.symm _) = B (f.symm x) (f.symm y)
    rw [hs g _, hs g _, hρ]
  obtain ⟨c, hci, hc⟩ := RealForm.of_symmetric U.act U.inner_act_act D (fun _ _ => hB _ _) hi hu
  refine ⟨(f.trans c.toLinearEquiv).trans f.symm, fun x => ?_, fun g x => ?_⟩
  · change f.symm (c (f (f.symm (c (f x))))) = x
    rw [f.apply_symm_apply, hci, f.symm_apply_apply]
  · change f.symm (c (f (X.ρ g x))) = X.ρ g (f.symm (c (f x)))
    rw [hf g x, hc g _, hs g _]

end FRep

namespace AntiHom

variable {X Y : FRep ℂ G} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W)
    (j : W ≃ₗ⋆[ℂ] W) (hj : ∀ g, Function.Commute j (σ g))
include hj

theorem dual (hX : X.UNITARY) (hY : X.dual.Iso Y) :
    finrank ℂ (X.ρ.IntertwiningMap σ) = finrank ℂ (Y.ρ.IntertwiningMap σ) := by
  obtain ⟨c, hc⟩ := hX.anti_dual hY
  exact finrank_eq (equiv X.ρ σ Y.ρ σ c j hc hj)

theorem even_symmetric (hs : ∀ w, j (j w) = -w)
    (hX : X.UNITARY) (B : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B x y = B y x) (hBi : Injective B)
    (hρ : ∀ g x y, B (X.ρ g x) (X.ρ g y) = B x y) :
    Even (finrank ℂ (X.ρ.IntertwiningMap σ)) := by
  obtain ⟨c, hci, hc⟩ := hX.conjugation B hB hBi hρ
  exact even X.ρ σ c j hc hj hci hs

end AntiHom

namespace HilbRep

variable (H : HilbRep G) (Q : QuatStr H)
    (hc : ∀ g, Function.Commute Q.J (H.ρ g))
include hc

theorem from_dual (X Y : URep G) (h : X.rep.dual.Iso Y.rep) :
    finrank ℂ (H.From X) = finrank ℂ (H.From Y) :=
  AntiHom.dual H.rep Q.J.toLinearEquiv hc X.rep_UNITARY h

theorem from_even (X : URep G) (B : X.Space →ₗ[ℂ] X.Space →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B x y = B y x) (hBi : Injective B)
    (hρ : ∀ g x y, B (X.act g x) (X.act g y) = B x y) :
    Even (finrank ℂ (H.From X)) :=
  AntiHom.even_symmetric H.rep Q.J.toLinearEquiv hc Q.sq X.rep_UNITARY B hB hBi hρ

end HilbRep

end OAI.NumberTheory.Langlands
