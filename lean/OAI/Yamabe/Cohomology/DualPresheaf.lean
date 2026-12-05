module

public import OAI.Yamabe.Cohomology.GradedSupport
public import OAI.Yamabe.Cohomology.DualComplex
public import OAI.Yamabe.Cohomology.Presheaf

namespace OAI

/-!
# The flabby dual of a spread
-/

open TopologicalSpace

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf.Graded
variable {X : Type*} [TopologicalSpace X] {E : RationalComplex}
    {s : SupportCosheaf X E} (hs : s.Graded) (D : ℤ)

@[expose] public def dualPresheaf : Presheaf X where
  sections U := (hs.sub U).dual D
  res e := {
    f := (Submodule.inclusion (s.mono e)).dualMap
    d _ := rfl
    p _ _ := rfl
  }
  self _ _ := rfl
  trans _ _ _ := rfl

private lemma extends' {U : Opens X} (a : (hs.dualPresheaf D) U) :
    ∃ b : E →ₗ[ℚ] ℚ, b.comp (s.subspace U).subtype = a :=
  LinearMap.exists_extend a

public theorem flabby_dualPresheaf : (hs.dualPresheaf D).Flabby where
  surj {U _} _ := by
    intro a
    obtain ⟨b,hb⟩ := hs.extends' D a
    exact ⟨b.comp (s.subspace U).subtype, hb⟩
  ext {U} a b h := by
    obtain ⟨a',rfl⟩ := hs.extends' D a
    obtain ⟨b',rfl⟩ := hs.extends' D b
    choose V hV e h using fun x : U => h x x.prop
    have cover : U ≤ ⨆ x, V x :=
      fun y hy => (le_iSup V ⟨y, hy⟩) (hV _)
    have step (x : U) (v : E) (hv : v ∈ s.subspace (V x)) : a' v = b' v :=
      LinearMap.congr_fun (h x) ⟨v,hv⟩
    exact LinearMap.ext fun v => s.ext_on V a' b' step _ (s.mono cover v.prop)
  glue {U} V _ _ a h := by
    choose g hg using fun x => hs.extends' D (a x)
    simp_rw [← hg] at h ⊢
    obtain ⟨b,hb⟩ := s.glue V g
      (fun x y v hv => LinearMap.congr_fun (h x y) ⟨v,hv⟩)
    exact ⟨b.comp (s.subspace U).subtype, fun x => LinearMap.ext fun v => hb x _ v.prop⟩

public theorem safe_dualPresheaf
    (b : ℤ)
    (h : ∀ U, ∀ n > b, (hs.sub U).Vanishes n) :
    (hs.dualPresheaf D).BoundedBelow :=
  ⟨D - b, fun U i hi => RationalComplex.dual_Z _ _ (h U _ (by omega))⟩

end Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf.Graded

end

end OAI
