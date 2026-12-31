module

public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
public import OAI.NumberTheory.Langlands.SmRep.Pull
public import OAI.NumberTheory.Langlands.SmRep.Iso

/-!
# Functoriality of coinvariants
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {U : Type} [Group U] [TopologicalSpace U]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
variable {π σ τ : SmRep G} {i : U →ₜ* G} {χ : U →ₜ* ℂˣ} {f : H →ₜ* G}
variable (i χ f)

lemma coinvProj_comm (π : SmRep G) (h : H) (x : π) :
    π.coinvProj i χ f (π.ρ (f h) x) = (π.coinv i χ f).ρ h (π.coinvProj i χ f x) :=
  (π.coinvProj i χ f).comm h x

def Hom.coinvDesc {ν : SmRep H} (q : (π.pull f).Hom ν)
    (hq : ∀ u x, q (π.ρ (i u) x) = (χ u : ℂ) • q x) : (π.coinv i χ f).Hom ν :=
  q.liftQ (π.relationSub i χ f) (by
    change Submodule.span ℂ _ ≤ q.ker.toSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨h,u,x,rfl⟩
    apply q.ker.stable h
    change q _ = 0
    rw [map_sub,hq,map_smul,sub_self])

@[simp] lemma Hom.coinvDesc_apply {ν : SmRep H} (q : (π.pull f).Hom ν) (hq) (x : π) :
    q.coinvDesc i χ f hq (π.coinvProj i χ f x) = q x := rfl

def Hom.coinv (T : π.Hom σ) : (π.coinv i χ f).Hom (σ.coinv i χ f) :=
  ((σ.coinvProj i χ f).comp (T.pull f)).coinvDesc i χ f (by
    intro u x
    simp only [comp_apply,pull_apply,T.comm,coinvProj_ρ])

@[simp] lemma Hom.coinv_apply (T : π.Hom σ) (x : π) :
    T.coinv i χ f (π.coinvProj i χ f x) = σ.coinvProj i χ f (T x) := rfl

def Iso.coinv (e : π.Iso σ) : (π.coinv i χ f).Iso (σ.coinv i χ f) :=
  (e.toHom.coinv i χ f).ofInverse (e.symm.toHom.coinv i χ f)
    (by intro x; obtain ⟨_,rfl⟩ := coinvProj_surjective _ _ _ _ x; simp)
    (by intro x; obtain ⟨_,rfl⟩ := coinvProj_surjective _ _ _ _ x; simp)

@[simp] lemma Iso.coinv_apply (e : π.Iso σ) (x : π) :
    e.coinv i χ f (π.coinvProj i χ f x) = σ.coinvProj i χ f (e x) := rfl

lemma IsIso.coinv (h : π.IsIso σ) : (π.coinv i χ f).IsIso (σ.coinv i χ f) :=
  (h.some.coinv i χ f).isIso

lemma Hom.coinv_surjective {T : π.Hom σ} (h : Function.Surjective T) :
    Function.Surjective (T.coinv i χ f) := by
  intro x
  obtain ⟨y,rfl⟩ := σ.coinvProj_surjective i χ f x
  obtain ⟨z,rfl⟩ := h y
  exact ⟨_,T.coinv_apply i χ f z⟩

lemma Hom.coinv_surjective_ker {T : π.Hom σ} (h : Function.Surjective T)
    (y : σ) (hy : σ.coinvProj i χ f y = 0) :
    ∃ x, π.coinvProj i χ f x = 0 ∧ T x = y := by
  have le : (σ.relationSub i χ f).toSubmodule ≤
      ((π.relationSub i χ f).map (T.pull f)).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,u,z,rfl⟩
    obtain ⟨x,rfl⟩ := h z
    refine ⟨_, Submodule.subset_span ⟨g,u,x,rfl⟩, ?_⟩
    change T _ = _
    rw [T.comm,map_sub,T.comm,map_smul]
  obtain ⟨x,hx,hxy⟩ := le (((σ.relationSub i χ f).proj_eq_zero y).mp hy)
  exact ⟨x,((π.relationSub i χ f).proj_eq_zero x).mpr hx,hxy⟩

lemma SES.coinv_exact {a : π.Hom σ} {b : σ.Hom τ} (h : SES a b)
    (y : σ.coinv i χ f) : b.coinv i χ f y = 0 ↔ ∃ x, a.coinv i χ f x = y := by
  constructor
  · obtain ⟨z,rfl⟩ := σ.coinvProj_surjective i χ f y
    rw [Hom.coinv_apply]
    intro hy
    obtain ⟨t,ht,he⟩ := Hom.coinv_surjective_ker i χ f h.surjective _ hy
    obtain ⟨x,hx⟩ := (h.exact (z - t)).mp (by rw [map_sub,he,sub_self])
    refine ⟨π.coinvProj i χ f x,?_⟩
    rw [Hom.coinv_apply,hx,map_sub,ht,sub_zero]
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := π.coinvProj_surjective i χ f x
    rw [Hom.coinv_apply,Hom.coinv_apply,h.comp_apply,map_zero]

end OAI.NumberTheory.Langlands.SmRep
