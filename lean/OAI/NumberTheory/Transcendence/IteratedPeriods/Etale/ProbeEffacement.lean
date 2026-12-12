module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.CohomologyEffacement
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiProbeComplex
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import OAI.NumberTheory.Transcendence.Geo.Betti.Local

/-!
# Effacement of Betti cohomology on probes

Local effacement of constant finite cohomology suffices to compute the
stalk of the family cohomology when the fiber cohomology is trivialized
through the relevant range of degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Betti

variable {B : Type} [TopologicalSpace B]

abbrev ProbeComplex.presheaf (N : ProbeComplex B) : (probeSite B).Objᵒᵖ ⥤ Cx where
  obj U := N.complex U.unop
  map f := N.restrict f.unop
  map_id U := N.restrict_id U.unop
  map_comp f g := N.restrict_comp g.unop f.unop

abbrev constantProbeComplex (B : Type) [TopologicalSpace B] (M : Type) [AddCommGroup M] :=
  singularProbeComplex (SpaceOver.forget B) M

private def constantAugmentation (M : Type) [AddCommGroup M] :
    (CxSh.const (probeSite B) (Cx.single 0 M)).Hom (constantProbeComplex B M).sheaf where
  app p := SS.augMap M (sing p.space.X)
  map i := by
    apply isSheafMap_of_generators
    intro p q f x
    rw [show (probeGenerator p q f).act ((CxSh.const _ (Cx.single 0 M)).sheets i) x = x from
      (probeGenerator p q f).act_const x]
    change ((probeGenerator p q f).actCx (constantProbeComplex B M).sheaf).f i _ = _
    rw [ProbeComplex.actCx_eq_restrict]
    rfl

namespace SiteComparison

variable {S : Site} (F : SiteComparison S (probeSite B))

/-- Classes with constant finite coefficients lift and efface locally. -/
def EffacesConstantCohomology : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Finite M] (i : ℤ),
    F.ComputesStalkCohomology (constantProbeComplex B M).presheaf i

lemma computesStalk_iff_derivedSections (N : ProbeComplex B) (b : N.sheaf.BoundedBelow)
    (c : ∀ i, N.SectionDecomposition i) (i : ℤ) :
    F.ComputesStalkCohomology N.presheaf i ↔
      F.ComputesStalkCohomology (derivedSections N.sheaf) i :=
  F.computesStalk_iff_of_natural_isos (fun U => (N.toDerivedSections U).H i)
    (fun U => N.toDerivedSections_qiso b c U i)
    (fun f x => by
      simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
      exact congrArg (fun b => Cx.Hom.H b i x) (N.toDerivedSections_comp_restrict f))

variable {F}

theorem EffacesConstantCohomology.computesDerivedStalk_single (h : F.EffacesConstantCohomology)
    (M : Type) [AddCommGroup M] [Finite M] :
    F.ComputesDerivedStalk ((AbSh.const _ M).single 0) := by
  have q : ((constantAugmentation (B := B) M).comp (AbSh.single.toConst _ 0 M)).Qiso :=
    fun p => contractible_augMap p.space.X
  exact (F.computesDerivedStalk_iff_of_qiso q).mpr fun i =>
    (F.computesStalk_iff_derivedSections (constantProbeComplex B M) ⟨0, fun _ => Betti.isGE⟩
      ((forgetLifts B).decomposition M) i).mp (h M i)

variable {L : Type} [TopologicalSpace L] {C : Type*} [Category* C]
  {A : Cell C} {D : C ⥤ SpaceOver L} {s : C(B, L)} {R : Type} [Ring R]
  {r i : ℤ} {st : A.Stiff D s}

/-- Trivializations of the relevant fiber cohomologies give local lifting and
effacement for the Betti complex of the family. -/
theorem EffacesConstantCohomology.computes_probeBettiComplex
    (h : F.EffacesConstantCohomology) (hr : ∀ j, r ≤ A.deg j)
    (flat : ∀ k, r ≤ k → k ≤ i → BettiTrivialization A D s R st k) :
    F.ComputesStalkCohomology (probeBettiComplex A D s R).presheaf i := by
  refine (F.computesStalk_iff_derivedSections _ (probeBettiComplex_boundedBelow ..)
    (probeBettiComplex_decomposition A D s R) _).mpr
    (F.computesStalk_of_postnikov (probeBettiComplex_isGE A D s R r hr).H fun k hk e =>
      F.computesDerivedStalk_shift ?_ k)
  let a := flat k hk e
  exact fun j => (F.computesStalk_iff_of_cochains (a.toConstantSheaf.single 0)
    (fun _ => a.toConstantSheaf.bijective_HOn _ (fun p _ => a.toConstantSheaf_bijective p) j)).mpr
      (h.computesDerivedStalk_single a.M j)

end SiteComparison

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
