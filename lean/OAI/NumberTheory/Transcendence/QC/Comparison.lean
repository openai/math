module

public import OAI.NumberTheory.Transcendence.QC.Presentations
public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.RingSh.Restriction
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Comparison of quasi-coherent sheaves and vector bundles

For the equivalence `RingSh.Realization.modEquivalence`, we show compatibility
with the predicates QC, FT, FP, VB: the first three correspond exactly to
Mathlib's quasi-coherence, finite-type and finite-presentation conditions;
VB corresponds to finite presentation plus local freeness.

See the `qc_iff`, `ft_iff`, `fp_iff`, `vb_iff` lemmas in namespace `QC.Bridge`.
They take an arbitrary identification, so can also be used for modules
constructed by the inverse functor, with `i` the counit.

We spell out the specialization to the equivalence for a scheme.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

-- sheafification at universe u
open scoped ToposInterop

variable (U : Opens X) (I J : Type u)

/-- The corresponding identification on the open. -/
def onIso : (e.overEquivalence U).functor.obj (M.onSet U) ≅ M'.over U :=
  e.overIso U M ≪≫ (overFunctor R' U).mapIso i

/-- Free modules correspond, by transporting the coproduct. -/
def overFreeIso :
    (e.overEquivalence U).functor.obj ((R.free I).onSet U) ≅ free I :=
  (isColimitOfPreserves (e.overEquivalence U).functor
    (isColimitFree R U I)).coconePointsIsoOfNatIso
      (isColimitFreeCofan I) (Discrete.natIso fun _ => e.overUnitIso U)

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

include i

lemma genOn_iff :
    M.GenOn U I ↔ ∃ σ : (M'.over U).GeneratingSections, σ.I = I := by
  rw [genOn_quotient_iff U.isOpen,
    quotientOf_iff (e.overEquivalence U) (onIso e i U) (overFreeIso e U I)]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨⟨I, (M'.over U).freeHomEquiv g, by simpa⟩, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.π, inferInstance⟩

lemma presOn_iff :
    M.PresOn U I J ↔
      ∃ σ : (M'.over U).Presentation, σ.generators.I = I ∧ σ.relations.I = J := by
  rw [presOn_presentedBy_iff U.isOpen,
    presentedBy_iff (e.overEquivalence U) (onIso e i U)
      (overFreeIso e U I) (overFreeIso e U J)]
  constructor
  · rintro ⟨f, g, h, ⟨l⟩⟩
    exact ⟨presentationOfIsCokernelFree f g h l, rfl, rfl⟩
  · rintro ⟨σ, rfl, rfl⟩
    exact ⟨_, _, _, ⟨σ.isColimit⟩⟩

lemma freeOn_iff :
    M.FreeOn U I ↔ ∃ σ : (M'.over U).GeneratingSections, σ.I = I ∧ IsIso σ.π := by
  rw [freeOn_iso_iff]
  constructor
  · rintro ⟨g⟩
    let a := (overFreeIso e U I).symm ≪≫
      (e.overEquivalence U).functor.mapIso g ≪≫ onIso e i U
    exact ⟨⟨I, (M'.over U).freeHomEquiv a.hom, by simpa using (inferInstance : Epi a.hom)⟩,
      rfl, by simpa [GeneratingSections.π] using a.isIso_hom⟩
  · rintro ⟨σ, rfl, h⟩
    exact ⟨(e.overEquivalence U).fullyFaithfulFunctor.preimageIso
      (overFreeIso e U _ ≪≫ asIso σ.π ≪≫ (onIso e i U).symm)⟩

omit i in
lemma covers (U : X → Opens X) (h : ∀ x, x ∈ U x) :
    (Opens.grothendieckTopology X).CoversTop U := by
  rw [Opens.coversTop_iff]
  exact IsOpenCover.mk (top_unique fun x _ => le_iSup U x (h x))

theorem qc_iff : M.QC ↔ M'.IsQuasicoherent := by
  constructor
  · intro h
    have a (x : X) :
        ∃ U : Opens X, x ∈ U ∧ Nonempty (M'.over U).Presentation := by
      obtain ⟨I, J, V, hV, p⟩ := h x
      obtain ⟨U, le, o, hx⟩ := mem_nhds_iff.mp hV
      obtain ⟨σ, -⟩ := (presOn_iff e i ⟨U, o⟩ I J).mp (p.mono le)
      exact ⟨⟨U, o⟩, hx, ⟨σ⟩⟩
    choose U hx p using a
    let q := QuasicoherentData.mk (M := M') X U (covers U hx) (fun x => (p x).some)
    exact q.isQuasicoherent
  · rintro ⟨⟨q⟩⟩ x
    obtain ⟨j, hx⟩ := ((Opens.coversTop_iff ..).mp q.coversTop).exists_mem x
    exact ⟨_, _, _, (q.X j).isOpen.mem_nhds hx, (presOn_iff e i _ _ _).mpr
      ⟨q.presentation j, rfl, rfl⟩⟩

theorem ft_iff : M.FT ↔ M'.IsFiniteType := by
  constructor
  · intro h
    have a (x : X) :
        ∃ (U : Opens X) (σ : (M'.over U).GeneratingSections), x ∈ U ∧ σ.IsFiniteType := by
      obtain ⟨I, _, V, hV, p⟩ := h x
      obtain ⟨U, le, o, hx⟩ := mem_nhds_iff.mp hV
      obtain ⟨σ, eI⟩ := (genOn_iff e i ⟨U, o⟩ (ULift I)).mp
        ((p.mono le).reindex Equiv.ulift.symm)
      exact ⟨⟨U, o⟩, σ, hx, ⟨eI.symm ▸ inferInstance⟩⟩
    choose U σ hx hσ using a
    let q := LocalGeneratorsData.mk (M := M') X U (covers U hx) σ
    constructor
    refine ⟨q, ?_⟩
    constructor; exact hσ
  · rintro ⟨q, hq⟩ x
    obtain ⟨j, hx⟩ := ((Opens.coversTop_iff ..).mp q.coversTop).exists_mem x
    have := hq.isFiniteType j
    exact ModSh.GenAt.ftAt (ι := (q.generators j).I)
      ⟨_, (q.X j).isOpen.mem_nhds hx, (genOn_iff e i _ _).mpr ⟨q.generators j, rfl⟩⟩

theorem fp_iff : M.FP ↔ M'.IsFinitePresentation := by
  constructor
  · intro h
    have a (x : X) :
        ∃ (U : Opens X) (σ : (M'.over U).Presentation), x ∈ U ∧ σ.IsFinite := by
      obtain ⟨I, J, _, _, V, hV, p⟩ := h x
      obtain ⟨U, le, o, hx⟩ := mem_nhds_iff.mp hV
      obtain ⟨σ, eI, eJ⟩ := (presOn_iff e i ⟨U, o⟩ (ULift I) (ULift J)).mp
        ((p.mono le).reindex Equiv.ulift.symm Equiv.ulift.symm)
      exact ⟨⟨U, o⟩, σ, hx, ⟨⟨eI.symm ▸ inferInstance⟩, ⟨eJ.symm ▸ inferInstance⟩⟩⟩
    choose U σ hx hσ using a
    let q := QuasicoherentData.mk (M := M') X U (covers U hx) σ
    constructor
    refine ⟨q, ?_⟩
    constructor; exact hσ
  · rintro ⟨q, hq⟩ x
    obtain ⟨j, hx⟩ := ((Opens.coversTop_iff ..).mp q.coversTop).exists_mem x
    exact ModSh.PresAt.fpAt
      (ι := (q.presentation j).generators.I) (κ := (q.presentation j).relations.I)
      ⟨_, (q.X j).isOpen.mem_nhds hx, (presOn_iff e i _ _ _).mpr
        ⟨q.presentation j, rfl, rfl⟩⟩

theorem locallyFree_iff :
    (∀ x, ∃ I : Type u, M.FreeAt x I) ↔ M'.IsLocallyFree := by
  constructor
  · intro h
    have a (x : X) :
        ∃ (U : Opens X) (σ : (M'.over U).GeneratingSections), x ∈ U ∧ IsIso σ.π := by
      obtain ⟨I, V, hV, p⟩ := h x
      obtain ⟨U, le, o, hx⟩ := mem_nhds_iff.mp hV
      obtain ⟨σ, -, hs⟩ := (freeOn_iff e i ⟨U, o⟩ I).mp (p.mono le)
      exact ⟨⟨U, o⟩, σ, hx, hs⟩
    choose U σ hx hσ using a
    let q := LocalGeneratorsData.mk (M := M') X U (covers U hx) σ
    constructor
    refine ⟨q, ?_⟩
    constructor; exact hσ
  · rintro ⟨q, hq⟩ x
    obtain ⟨j, hx⟩ := ((Opens.coversTop_iff ..).mp q.coversTop).exists_mem x
    exact ⟨_, _, (q.X j).isOpen.mem_nhds hx, (freeOn_iff e i _ _).mpr
      ⟨q.generators j, rfl, hq.isIso j⟩⟩

theorem vb_iff : M.VB ↔ M'.IsFinitePresentation ∧ M'.IsLocallyFree := by
  rw [← fp_iff e i, ← locallyFree_iff e i]
  constructor
  · intro h
    refine ⟨h.fp, fun x => ?_⟩
    obtain ⟨I, -, V, hV, p⟩ := h x
    exact ⟨ULift I, V, hV, p.reindex Equiv.ulift.symm⟩
  · rintro ⟨h, g⟩ x
    obtain ⟨I, g⟩ := g x
    exact (h x).vbAt_of_free g.free

end QC.Bridge
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.QC.Bridge.Scheme

open CategoryTheory AlgebraicGeometry
open scoped RingSh.Realization

variable {X : Scheme.{0}} (M : ModSh.{0, 0, 0} X.𝒪)

lemma qc_iff : M.QC ↔ SheafOfModules.IsQuasicoherent (X.modFunctor.obj M) :=
  QC.Bridge.qc_iff X.ringRealization (Iso.refl _)

lemma ft_iff : M.FT ↔ SheafOfModules.IsFiniteType (X.modFunctor.obj M) :=
  QC.Bridge.ft_iff X.ringRealization (Iso.refl _)

lemma fp_iff : M.FP ↔ SheafOfModules.IsFinitePresentation (X.modFunctor.obj M) :=
  QC.Bridge.fp_iff X.ringRealization (Iso.refl _)

lemma vb_iff : M.VB ↔
    SheafOfModules.IsFinitePresentation (X.modFunctor.obj M) ∧
    SheafOfModules.IsLocallyFree (X.modFunctor.obj M) :=
  QC.Bridge.vb_iff X.ringRealization (Iso.refl _)

end OAI.NumberTheory.Transcendence.QC.Bridge.Scheme
