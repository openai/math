module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.ThresholdProperties
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.Numerical.CartierClasses
import OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDimension
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

/-! # ThresholdComparison facts on the threshold: assembly -/

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory AlgebraicGeometry Numerical

namespace ThresholdComparison

attribute [local instance] IsProjective.of_isClosedImmersion

/-! ## Independence of presentations of test curves -/

lemma zeros_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (s : Y.Raw) :
    zeros (f.rawMap s) = zeros s := by
  refine finsum_eq_of_bijective _ ⟨f.isOpenEmbedding.injective, f.surjective⟩ fun x => ?_
  -- compare mathlib Localization.AtPrime.Extension L199
  rw [Module.length_quotient, Module.length_quotient]
  have e : Ideal.span {f.rawMap s x} = (Ideal.span {s (f x)}).map (f.mapOs x) :=
    by rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [e, ← Ideal.coheight_comap_of_surjective _ (f.bijective_mapOs x).surjective,
    Ideal.comap_map_of_bijective _ (f.bijective_mapOs x)]

lemma isDegree_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] {L : Y.Line} {d : ℤ}
    (h : IsDegree L d) : IsDegree (f.lineMap L) d := by
  obtain ⟨M, s, t, hs, ns, ht, nt, rfl⟩ := h
  have ne (u : Y.Raw) (nu : ∀ x, u x ≠ 0) (x : X) : f.rawMap u x ≠ 0 :=
    (map_ne_zero_iff _ (f.bijective_mapOs x).injective).mpr (nu _)
  exact ⟨f.lineMap M, _, _, by simpa only [map_mul] using hs.pull f,
    ne s ns, ht.pull f, ne t nt, by rw [zeros_iso, zeros_iso]⟩

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}

lemma curves (π : X ⟶ Sp k) [IsProjective π]
    (L : X.Line) (a b : Test X) (e : Set.range a.i = Set.range b.i) :
    degrees L a = degrees L b := by
  have := a.integral
  have := b.integral
  have := a.closed
  have := b.closed
  obtain ⟨u, _, h⟩ := presentation_iso e
  unfold degrees
  congr 1
  rw [← isDegree_iff (a.i ≫ π) a.dim, ← h,
    Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  exact isDegree_iso u ((isDegree_iff (b.i ≫ π) b.dim).mpr rfl)

end ThresholdComparison

public theorem thresholdComparison : ThresholdComparisonTheorem := by
  intro k _ _ _ X _ π _
  have := IsProjective.isProper π
  have := nOne_finite π
  exact
    { zeros_finite := fun hd L s hs h => by
        have f := finiteZeros π hd.le hs h
        exact ⟨f.length, f.finite, f.closed⟩
      degree_def := fun hd _ _ => isDegree_iff π hd
      degree_section := fun hd _ _ => degree_eq_zeros π hd
      degree_mul := fun hd => degree_mul π hd
      num_mul := numClass_mul π
      num_iso := fun _ _ => numClass_congr π
      curves := ThresholdComparison.curves π
      eff_cartier := eff_cartier_classes π
      finite_dim := nOne_finite π
      topology := numericalTopology_eq _
      independent := by
        intro D H t g Y _ _ i _ hne V V' f hf f' hf'
        exact g.threshold_eq canonicalSpec i hne hf hf' }

end OAI.NumberTheory.Vojta.Geometry
