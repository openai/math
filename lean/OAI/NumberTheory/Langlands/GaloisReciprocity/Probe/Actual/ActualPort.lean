module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchInd
public import OAI.NumberTheory.Langlands.RatComp
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree

/-! Actual rational port. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual

open GlobalLanglandsGroup LocalWeil

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  (q : Nat.Primes)

abbrev bot := FinPlace.ratEquiv.symm

def arrow : ClosureHom (bot q).Comp ℚ_[q.val] :=
  ClosureHom.of ((bot q).ratCompEquiv q.val).toRingHom

lemma continuous : Continuous (arrow q).base :=
  ((bot q).ratCompEquiv q.val).continuous

abbrev lower : WP q →ₜ* LocalWeil (bot q).Comp :=
  map (arrow q) (continuous q)

lemma onto : Function.Surjective (lower q) := by
  change Function.Surjective (lower q).toMonoidHom
  rw [← MonoidHom.range_eq_top, ← Subgroup.index_eq_one, index_map]
  let := (arrow q).base.toAlgebra
  let h := ((bot q).ratCompEquiv q.val).bijective
  let e := AlgEquiv.ofBijective (Algebra.ofId (bot q).Comp ℚ_[q.val]) h
  exact e.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)

def loc : WP q × SU2 →ₜ* K :=
  (π K).comp ((locFin K (.id ℚ) (bot q)).comp ((lower q).prodMap (.id _)))

variable [LocCompatible K]

lemma alpha : ∃ a : ClosureHom ℚ ℚ_[q.val], ∀ w x,
    GalCompact.gal K (loc K q (w,x)) = a.galMap (toGalois _ w) := by
  obtain ⟨g,hg⟩ := LocCompatible.gal_fin (K := K) (.id ℚ) (bot q) (bot q).loc
    (Subsingleton.elim ..)
  refine ⟨(arrow q).comp ((bot q).loc.comp (.auto g⁻¹)), fun w x => ?_⟩
  refine (ZF.galMap_gal K (.id ℚ) (locFin K _ (bot q) (lower q w, x))).symm.trans ?_
  simp [hg, ClosureHom.auto_galMap_apply, lower, toGalois_map,
    ClosureHom.comp_galMap_apply]

/-- Standard rational port. -/
def port (q) : Port K q := ⟨(alpha K q).choose, loc K q, (alpha K q).choose_spec⟩

lemma loc_port : (port K q).loc = loc K q := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Actual
