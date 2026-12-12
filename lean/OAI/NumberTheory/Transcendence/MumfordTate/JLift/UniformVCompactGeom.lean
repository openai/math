module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVSpec
-- Reuse our internal construction; avoids triggering rebuild.
import all OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVCompact

/-!
# Geometric variant of `Node.exists_compactification`
-/

open CategoryTheory Limits AlgebraicGeometry Scheme Hom Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

variable {A : Type} [CommRing A]

open Compact

local notation "S" => Sp A[X]

lemma geom {N : Scheme} (i : N ⟶ ProjectiveLine S) [IsClosedImmersion i]
    {K : Type} [Field K] (t : Sp K ⟶ S) :
    ∀ y z : ↥(pullback (p i) t : Scheme),
      pullback.fst (p i) t y ∉ chart i 1 →
      pullback.fst (p i) t z ∉ chart i 1 → y = z := by
  obtain ⟨g, hg⟩ : ∃ g, IsPullback g (pullback.fst (p i) t) (ProjectiveLine.map t) i :=
    ⟨_, (IsPullback.of_hasPullback (p i) t).flip.of_right'
      (ProjectiveLine.isPullback_map t).flip⟩
  have : IsClosedImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  have lone (z) (hz : pullback.fst (p i) t z ∉ chart i 1) :
      g z = ProjectiveLine.center _ 0 default := by
    have : g z ∉ ProjectiveLine.chart (Sp K) 1 := by
      intro he
      apply hz
      change ((pullback.fst (p i) t ≫ i) ≫ prod.snd) z ∈ PSpace.chart 1
      rw [← hg.w, Category.assoc, ProjectiveLine.map_snd]
      exact he
    obtain ⟨w, hw⟩ := (ProjectiveLine.range_center (Sp K) (by decide : (0 : Fin 2) ≠ 1)).symm.subset this
    exact hw.symm.trans (congrArg _ (Subsingleton.elim ..))
  intro y z hy hz
  exact g.isClosedEmbedding.injective ((lone y hy).trans (lone z hz).symm)

variable (a : A)

public theorem Node.exists_compactification_geom :
    ∃ (N : Scheme) (p : N ⟶ Sp A[X]) (j : Sp (Node a) ⟶ N) (k : Sp A[X] ⟶ N)
      (D : Scheme) (d : D ⟶ Sp A[X]) (e : ProjectiveLine D ⟶ N),
      IsProper p ∧ LocallyOfFinitePresentation p ∧
      IsOpenImmersion j ∧ j ≫ p = Sp.map (Node.proj a) ∧
      IsOpenImmersion k ∧ k ≫ p ≫ Sp.map C = Sp.map C ∧
      (∀ (K : Type) [Field K] (x : Sp K ⟶ N), x default ∉ Set.range k →
        ∀ z : ↥(pullback p (x ≫ p) : Scheme), pullback.fst p (x ≫ p) z ∉ Set.range k →
          z = (pullback.lift (f := p) (g := x ≫ p) x (𝟙 _) (Category.id_comp _).symm) default) ∧
      IsClosedImmersion d ∧ LocallyOfFinitePresentation d ∧
      IsPullback e (ProjectiveLine.π D) p d ∧
      ∀ U : (Sp A[X]).Opens, (∀ x ∈ U, x ∉ Set.range d) → IsIso (p ∣_ U) := by
  obtain ⟨N, i, hi, h⟩ := existsModel a
  obtain ⟨f, hf, fe⟩ := nodeIso h
  obtain ⟨g, hg, ge⟩ := lineIso h
  obtain ⟨e, he⟩ := exceptional h
  refine ⟨N, p i, f ≫ (Compact.chart i 0).ι, g ≫ (Compact.chart i 1).ι, _, d a, e,
    inferInstance, lfp h, inferInstance, by rwa [Category.assoc],
    inferInstance, by rwa [Category.assoc], ?_, inferInstance, inferInstance, he, isoAway h⟩
  have eq : Set.range (g ≫ (Compact.chart i 1).ι) = ↑(Compact.chart i 1) := by
    change Set.range ((Compact.chart i 1).ι ∘ g) = _
    rw [Set.range_comp, (show Function.Surjective g from g.surjective).range_eq,
      Set.image_univ, Opens.range_ι]
  rw [eq]
  intro K _ x hx z hz
  refine geom i _ _ _ hz ?_
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  exact hx

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
