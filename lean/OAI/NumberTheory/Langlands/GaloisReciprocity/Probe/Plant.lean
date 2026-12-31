module

import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ground
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Fitting
import OAI.NumberTheory.Langlands.FRep.GeomRes

/-!
# Planting global blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup

variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

namespace ProbeData.Seed

variable {d : ProbeData ι (fieldMask e)} {X : d.I ⊕ d.J → FRep (QpBar ℓ) (AbsGal F)}

lemma loc_comp (h : d.Seed X) (s : Split (fieldMask e) ℓ)
    (β : ClosureHom F ℚ_[ℓ]) (i) :
    d.loc s (β.comp e) i = (X i).galRes β := by
  rw [loc, h.rep, fieldMask.view, FRep.comp_comp, FRep.galRes]
  congr 1
  exact MonoidHom.ext (s.loc_comp β)

lemma valid [GeoAPI] (g : Ground K e ι) (h : d.Seed X) : d.Valid where
  normal := g.normal
  split := g.split
  simple i := by
    rw [h.rep, fieldMask.view]
    exact (h.simple i).comp_of_surjective (fieldMask.toAbs e).surjective
  continuous i := by
    rw [h.rep, fieldMask.view]
    exact (h.cool i).geom.isContinuous.comp _ (fieldMask.toAbs e).continuous
  lc_x := h.lc_x
  lc_y := h.lc_y
  unit_x := h.unit_x
  unit_y := h.unit_y
  cm_x := h.cm_x
  cm_y := h.cm_y
  alg_x a i := (mem_maximalCM.mp (h.cm_x a i)).1
  alg_y a i := (mem_maximalCM.mp (h.cm_y a i)).1
  chord_invar := h.chord_invar
  chord := h.chord
  geom α i := by
    obtain ⟨β, rfl⟩ := g.split.exists_lift α
    rw [h.loc_comp]
    exact (h.cool i).geom.localGalRes β
  interval α τ := by
    obtain ⟨β, rfl⟩ := g.split.exists_lift α
    simp_rw [h.loc_comp, (h.cool _).geom.localHT_galRes]
    exact h.interval _
  profile hs α τ a g' := by
    obtain ⟨β, rfl⟩ := g.split.exists_lift α
    simp_rw [h.loc_comp, (h.cool _).geom.localHT_galRes]
    exact h.profile hs _ _ _

end ProbeData.Seed

variable [Stabilizers K] [GeoAPI] [SmolderAPI] [IndFrobAPI] [LiftAPI K]

theorem plant
    (ha : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
      {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal F)}
      {P : Param (ZF K e)},
      Cool ι X → X.Simple → Satake ι X P → P.Simple → P.TimeTrivial →
        Reel.Matched ι 0 (fieldMask.view e X) (fieldMask.compact e P)) :
    Plant K where
  primed g h :=
    { h.valid g with
      flat := fun i => g.flat (h.cool i)
      fittable := ProbeData.fittable _ _ h.rep
        (fun i => (h.cool i).geom.finitelyRamified) (fun i => (h.cool i).geom.isContinuous)
      matches' := fun i => by
        rw [h.rep]
        exact ha (h.cool i) (h.simple i) (g.sat (h.cool i))
          ((g.simple (h.cool i)).mpr (h.simple i)) (g.flat (h.cool i)) }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
