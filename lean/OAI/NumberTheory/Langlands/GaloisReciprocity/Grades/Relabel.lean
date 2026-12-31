module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.MotionIndex

/-! # BC relabels cusps along field isomorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

open GlobalLanglandsGroup

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- BC of every isobar along f just relabels, in full local-parameter terms. -/
def Relabels (f : F →+* E) : Prop :=
  ∃ g : TotalCusp F → TotalCusp E,
    (∀ π, (g π).rank = π.rank) ∧
    (∀ (b : LocalMaps f) (π), (g π).cusp.params = π.cusp.params.bc b) ∧
    ∀ I : Isobar F, I.bc f = I.map g

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {e : ClosureHom ℚ F} {k : ClosureHom ℚ E}

lemma surjective_arc (a : MotionArc K e k) (h : Function.Surjective a.f.base) :
    Function.Surjective a.map := by
  apply (MonoidHom.range_eq_top (f := a.map.toMonoidHom)).mp
  rw [← Subgroup.index_eq_one, a.index_map]
  let := a.f.base.toAlgebra
  change Module.finrank F E = 1
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨a.f.base.injective, h⟩

variable [HasCoeff K] [Corr K]

private lemma relabels_arc (hc : Fun.TransferCoeff K) (ht : Fun.Transfer)
    (a : MotionArc K e k) (hs : Function.Surjective a.f.base) :
    Relabels a.f.base := by
  let f := a.f.base
  have hb := (hc.base a).bc
  have hsing (π : TotalCusp F) : ∃ σ : TotalCusp E, Isobar.bc f {π} = {σ} := by
    apply (hb {π}).cuspidal.mpr
    rw [Param.simple_comp_of_denseRange _ _ (surjective_arc a hs).denseRange]
    exact (Isobar.hasCoefficient rfl).cuspidal.mp ⟨_, rfl⟩
  choose g hg using hsing
  refine ⟨g, ?_, ?_, ?_⟩
  · intro π
    have h := (hb {π}).rank
    rw [hg, Param.dim_comp, Isobar.dim] at h
    simpa using h
  · intro b π
    have h := ((ht.base f).bc {π} b).params
    rw [hg] at h
    change (Isobar.of (g π).cusp).params = (Isobar.of π.cusp).params.bc b at h
    simpa using h
  · intro I
    apply Isobar.globalParam_injective K k
    rw [(hb I).eq]
    induction I using Multiset.induction with
    | empty => simp [Isobar.globalParam_zero]
    | @cons π I ih =>
      rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add (g π),
        ← hg, Isobar.globalParam_add, Isobar.globalParam_add, Param.comp_add,
        ih, (hb {π}).eq]

lemma relabels (hc : Fun.TransferCoeff K) (ht : Fun.Transfer) (f : F →+* E)
    (hs : Function.Surjective f) : Relabels f := by
  let e := ClosureHom.of (algebraMap ℚ F)
  let h := ClosureHom.of f
  let a : MotionArc K e (h.comp e) := .incl K h rfl
  exact relabels_arc hc ht a hs

end OAI.NumberTheory.Langlands.GaloisReciprocity.Grades
