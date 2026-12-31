module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuLaw

/-!
# Naturality of reading in the motion group
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu
section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {F : Type} [Field F] [NumberField F]
  (μ : Place F → Measure (TimeGroup G))
  (E : Param (TimeGroup H))
  (f : TimeGroup G ≃ₜ* TimeGroup H)
  (ht : ∀ z, (f z).1 = z.1)
private theorem emb : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding

include ht

private theorem lam (σ : Measure (TimeGroup G)) :
    lambda (σ.map f) = (lambda σ).map f := by
  have hm : Measurable f := f.continuous.measurable
  ext s hs
  rw [Measure.map_apply hm hs, lambda, lambda, withDensity_apply _ hs, withDensity_apply _ (hm hs),
    setLIntegral_map hs (by fun_prop) hm]
  simp only [ht]

theorem readArtin_map (v : FinPlace F) :
    readArtin (fun w => (μ w).map f) E v =
      readArtin μ (E.comp f) v := by
  unfold readArtin
  rw [lam f ht, (emb f).setIntegral_map]
  simp [ht]

theorem readEuler_map :
    readEuler (fun w => (μ w).map f) E =
      readEuler μ (E.comp f) := by
  apply EulerData.ext
  · funext v
    simp only [readEuler, readRoots, lam f ht, (emb f).setIntegral_map]
    simp [ht]
  · funext v
    simp only [readEuler, readArch, (emb f).setIntegral_map]
    simp [ht]
  · simp [readEuler, readArtin_map μ E f ht]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [FullLocal K] [NuLaw K]
  {L : Type} [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [HasContact L]
  [FullLocal L] [NuLaw L]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (f : ZF K ι ≃ₜ* ZF L ι)
  (ht : ∀ z, (f z).1 = z.1)
  (h : ∀ v, (nu K ι v).map f = nu L ι v)
  (E : Param (ZF L ι))
include ht h

theorem fullEuler_comp : (E.comp (f : ZF K ι →ₜ* ZF L ι)).fullEuler = E.fullEuler := by
  rw [NuLaw.read, NuLaw.read, ← readEuler_map _ _ f ht]
  rw [funext h]

theorem artin_comp (v : FinPlace F) :
    ((E.comp f).comp (Prolong.std K ι v).locFin).artin =
      (E.comp (Prolong.std L ι v).locFin).artin := by
  rw [NuLaw.artin, NuLaw.artin, ← readArtin_map _ _ f ht]
  rw [funext h]

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve
