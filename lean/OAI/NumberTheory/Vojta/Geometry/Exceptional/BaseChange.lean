module

public import OAI.NumberTheory.Vojta.Geometry.Exceptional.UniformSlope
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.ClosedDescent

/-!
# The geometric exceptional locus

Formation commutes with extension of algebraically closed fields.
Ascension of badness uses base-change invariance of log-general type.
Descension: for any bad subvariety upstairs, its image closure downstairs
is again bad. Otherwise the bad union relative to that closure (after base
change) is proper; it is Galois-stable and closed, so can't project densely.
Cf. [L], “The maximal open”; this argument avoids needing a uniform result
from the dense-open theorem relative to field extension.

The geometric exceptional locus then descends over arbitrary fields by a
point chase.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Exceptional

attribute [local instance low] IsProjective.isProper IsProjective.of_isClosedImmersion

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}} [CharZero k]
    (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenTheorem)

variable {π : X ⟶ Sp k} [IsProjective π] {D : Set X}
    {π' : Y ⟶ Sp K} {p : Y ⟶ X} {i : Sp K ⟶ Sp k}

include canon

lemma preimage_badUnion_subset [IsAlgClosed k] (hD : IsClosed D)
    (hb : IsPullback p π' π i) :
    p ⁻¹' badUnion π D ⊆ badUnion π' (p ⁻¹' D) := by
  rintro y (hy | ⟨Z, _, _, j, _, hd, hl, hy⟩)
  · exact .inl hy
  have := CanonicalSpec.charZero i
  have : IsProjective π' := MorphismProperty.of_isPullback hb inferInstance
  have := geom_integral_of_closed (j ≫ π)
  have h := IsPullback.of_hasPullback j p
  have h' := h.paste_vert hb
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ h'
  rw [← canon.logGeneral_baseChange (hD.preimage j.continuous) hd h'] at hl
  apply subset_badUnion (hD.preimage p.continuous) (pullback.snd j p)
  · change ¬ LogGeneral _ ((pullback.snd j p ≫ p) ⁻¹' D)
    rw [← h.w]
    exact hl
  · rw [range_fst_of_isPullback h.flip]
    exact hy

lemma galois [IsAlgClosed K] (hD : IsClosed D)
    (hb : IsPullback p π' π i) (s : Sp K ⟶ Sp K) [IsIso s] (h : s ≫ i = i) :
    ∃ g : Y ⟶ Y, g ≫ p = p ∧ g ≫ π' = π' ≫ s ∧
      Set.MapsTo g (badUnion π' (p ⁻¹' D)) (badUnion π' (p ⁻¹' D)) := by
  obtain ⟨g, e, e'⟩ := hb.exists_lift p (π' ≫ s) (by rw [Category.assoc, h, hb.w])
  have hg : IsPullback g π' π' s := .of_right (by rwa [e, h]) e' hb
  have := hg.isIso_fst_of_isIso
  have hi : IsPullback (inv g) π' π' (inv s) := .of_horiz_isIso
    ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, e', Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩
  have := CanonicalSpec.charZero i
  have : IsProjective π' := MorphismProperty.of_isPullback hb inferInstance
  have he : inv g ⁻¹' (p ⁻¹' D) = p ⁻¹' D := by
    change (inv g ≫ p) ⁻¹' D = _
    rw [show inv g ≫ p = p by rw [IsIso.inv_comp_eq, e]]
  refine ⟨g, e, e', fun y hy ↦ ?_⟩
  rw [← he]
  apply preimage_badUnion_subset canon (hD.preimage p.continuous) hi
  change (g ≫ inv g) y ∈ badUnion π' (p ⁻¹' D)
  rwa [IsIso.hom_inv_id]

include lcd

open Scheme.IdealSheafData in
lemma eq_univ_of_projects_dense [IsAlgClosed K] [AlgebraicGeometry.IsReduced X]
    (hD : IsClosed D) (hb : IsPullback p π' π i)
    (hd : Dense (p '' badUnion π' (p ⁻¹' D))) :
    badUnion π' (p ⁻¹' D) = Set.univ := by
  have := CanonicalSpec.charZero i
  have : IsProjective π' := MorphismProperty.of_isPullback hb inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback hb.flip inferInstance
  let I := vanishingIdeal ⟨_, badUnion_closed (π := π') canon (lcd K) (hD.preimage p.continuous)⟩
  have he : Set.range I.subschemeι = badUnion π' (p ⁻¹' D) := by simp [I]
  have : IsDominant (I.subschemeι ≫ p) :=
    ⟨by rw [← he, ← Set.range_comp] at hd; exact hd⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (I.subschemeι ≫ p)
  suffices IsIso I.subschemeι from he ▸ I.subschemeι.surjective.range_eq
  obtain ⟨φ, rfl⟩ := Spec.map_surjective i
  let : Algebra k K := φ.hom.toAlgebra
  apply OAI.NumberTheory.Transcendence.Geo.iso_closed_galois hb
  intro σ
  have : IsIso (Sp.map σ.toAlgHom.toRingHom) := by
    refine ⟨Sp.map σ.symm.toAlgHom.toRingHom, ?_, ?_⟩ <;>
      rw [← Sp.map_comp, ← Sp.map_id] <;>
      exact congrArg Sp.map (RingHom.ext fun x ↦ by simp)
  obtain ⟨g, e, e', hg⟩ := galois canon hD hb (Sp.map σ.toAlgHom.toRingHom) (by
    change _ ≫ Sp.map (algebraMap k K) = Sp.map (algebraMap k K)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun x ↦ σ.commutes x))
  obtain ⟨z, hz⟩ := IsClosedImmersion.exists_lift_of_reduced (I.subschemeι ≫ g) I.subschemeι
    (by rw [← he] at hg; rintro _ ⟨x, rfl⟩; exact hg (Set.mem_range_self x))
  exact ⟨z, by rw [← Category.assoc, hz, Category.assoc, e],
    by rw [← Category.assoc, hz, Category.assoc, e']⟩

lemma badUnion_baseChange [IsAlgClosed k] [IsAlgClosed K] (hD : IsClosed D)
    (hb : IsPullback p π' π i) : p ⁻¹' badUnion π D = badUnion π' (p ⁻¹' D) := by
  have := CanonicalSpec.charZero i
  have : QuasiCompact p := MorphismProperty.of_isPullback hb.flip inferInstance
  refine (preimage_badUnion_subset canon hD hb).antisymm ?_
  rintro y (hy | ⟨V, _, _, f, _, hd, hl, v, rfl⟩)
  · exact .inl hy
  -- Take closure Z of the projection of the bad subvariety f.
  obtain ⟨Z, hZ, j, hj, g, hg, e⟩ :
      ∃ (Z : Scheme) (_ : IsIntegral Z) (j : Z ⟶ X) (_ : IsClosedImmersion j)
        (g : V ⟶ Z), IsDominant g ∧ g ≫ j = f ≫ p :=
    ⟨_, isIntegral_image (f ≫ p), (f ≫ p).imageι, inferInstance,
      (f ≫ p).toImage, inferInstance, by simp⟩
  apply subset_badUnion hD j _ (show (f ≫ p) v ∈ Set.range j by rw [← e]; exact ⟨_, rfl⟩)
  -- Z itself must be bad: the relative bad union on Z_K projects densely to Z
  -- because f factors through Z_K and is still bad there.
  intro hz
  have := geom_integral_of_closed (j ≫ π)
  have h := IsPullback.of_hasPullback j p
  have h' := h.paste_vert hb
  obtain ⟨a, e₁, e₂⟩ := h.exists_lift g f e
  have ed : a ⁻¹' (pullback.fst j p ⁻¹' (j ⁻¹' D)) = f ⁻¹' (p ⁻¹' D) := by
    change ((a ≫ pullback.fst j p) ≫ j) ⁻¹' D = _
    rw [e₁, e]
    rfl
  have : IsProjective (pullback.snd j p ≫ π') := MorphismProperty.of_isPullback h' inferInstance
  have hc := hD.preimage j.continuous
  have hc' := hc.preimage (pullback.fst j p).continuous
  have hn' : pullback.fst j p ⁻¹' (j ⁻¹' D) ≠ Set.univ := by
    intro ht
    rw [ht, Set.preimage_univ] at ed
    exact hd ed.symm
  have hn : j ⁻¹' D ≠ Set.univ := by intro ht; exact hn' (by rw [ht, Set.preimage_univ])
  rw [← canon.logGeneral_baseChange hc hn h'] at hz
  apply badUnion_ne_univ canon (lcd K) hc' hn' hz
  apply eq_univ_of_projects_dense canon lcd hc h'
  have : IsClosedImmersion (a ≫ pullback.snd j p) := by rw [e₂]; infer_instance
  have := IsClosedImmersion.of_comp a (pullback.snd j p)
  apply g.denseRange.mono
  rintro _ ⟨x, rfl⟩
  rw [← e₁]
  refine ⟨a x, subset_badUnion hc' a ?_ (Set.mem_range_self x), rfl⟩
  rwa [← Category.assoc, e₂, ed]

private lemma at_lift [IsAlgClosed K] (hD : IsClosed D)
    (hb : IsPullback p π' π i)
    {L : Type} [Field L] [IsAlgClosed L] (x : Sp L ⟶ Y)
    {a : Sp L ⟶ X} (e : x ≫ p = a) (t : Sp L)
    {W : Scheme} {b : W ⟶ X} {q : W ⟶ Sp L} (hw : IsPullback b q π (a ≫ π))
    (s : Sp L ⟶ W) (h₁ : s ≫ b = a) (h₂ : s ≫ q = 𝟙 _) :
    x t ∈ badUnion π' (p ⁻¹' D) ↔ s t ∈ badUnion q (b ⁻¹' D) := by
  have := CanonicalSpec.charZero i
  have : IsProjective π' := MorphismProperty.of_isPullback hb inferInstance
  have hi : (x ≫ π') ≫ i = a ≫ π := by
    rw [Category.assoc, ← hb.w, ← Category.assoc, e]
  obtain ⟨g, e₁, e₂⟩ := hb.exists_lift b (q ≫ x ≫ π') (by rw [Category.assoc, hi, hw.w])
  have hg : IsPullback g q π' (x ≫ π') := .of_right (by rwa [e₁, hi]) e₂ hb
  have es : s ≫ g = x := hb.hom_ext (by rw [Category.assoc, e₁, h₁, e])
    (by rw [Category.assoc, e₂, ← Category.assoc, h₂, Category.id_comp])
  rw [← es]
  change s t ∈ g ⁻¹' badUnion π' (p ⁻¹' D) ↔ _
  rw [badUnion_baseChange canon lcd (hD.preimage p.continuous) hg, ← e₁]
  rfl

lemma descent [IsAlgClosed K] (hD : IsClosed D)
    (hb : IsPullback p π' π i)
    {L : Type} [Field L] [IsAlgClosed L] {Z : Scheme} {π'' : Z ⟶ Sp L}
    {q : Z ⟶ X} {j : Sp L ⟶ Sp k} (hq : IsPullback q π'' π j)
    (y : Y) (z : Z) (h : p y = q z) :
    y ∈ badUnion π' (p ⁻¹' D) ↔ z ∈ badUnion π'' (q ⁻¹' D) := by
  obtain ⟨v, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback p q) y z h
  obtain ⟨R, _, _, f, t, rfl⟩ :
      ∃ (R : Type) (_ : Field R) (_ : IsAlgClosed R) (f : Sp R ⟶ pullback p q) (t : Sp R),
        f t = v :=
    ⟨_, inferInstance, inferInstance, geomBase _ ≫ (pullback p q).fromSpecResidueField v,
      Classical.arbitrary _, Scheme.fromSpecResidueField_apply v _⟩
  let a := (f ≫ pullback.fst p q) ≫ p
  have hw := IsPullback.of_hasPullback π (a ≫ π)
  obtain ⟨s, h₁, h₂⟩ := hw.exists_lift a (𝟙 _) (Category.id_comp _).symm
  exact (at_lift canon lcd hD hb (f ≫ pullback.fst p q) rfl t hw s h₁ h₂).trans
    (at_lift canon lcd hD hq (f ≫ pullback.snd p q)
      (by unfold a; rw [Category.assoc, Category.assoc, pullback.condition]) t hw s h₁ h₂).symm

lemma exceptional_baseChange_algClosed [IsAlgClosed K] (hD : IsClosed D)
    (hb : IsPullback p π' π i) :
    p ⁻¹' exceptional π D = badUnion π' (p ⁻¹' D) := by
  have hg := IsPullback.of_hasPullback π (geomBase k)
  ext y
  constructor
  · rintro ⟨z, hz, e⟩
    exact (descent canon lcd hD hg hb z y e).mp hz
  · intro hy
    obtain ⟨z, e⟩ := (geomProj π).surjective (p y)
    exact ⟨z, (descent canon lcd hD hg hb z y e).mpr hy, e⟩

lemma exceptional_baseChange (hD : IsClosed D) (hb : IsPullback p π' π i) :
    p ⁻¹' exceptional π D = exceptional π' (p ⁻¹' D) := by
  have := CanonicalSpec.charZero i
  have : IsProjective π' := MorphismProperty.of_isPullback hb inferInstance
  have h := IsPullback.of_hasPullback π' (geomBase K)
  apply (geomProj π').surjective.preimage_injective
  exact (exceptional_baseChange_algClosed canon lcd hD (h.paste_horiz hb)).trans
    (exceptional_baseChange_algClosed canon lcd (hD.preimage p.continuous) h).symm

lemma exceptional_closed (hD : IsClosed D) : IsClosed (exceptional π D) := by
  exact (Flat.isQuotientMap_of_surjective (geomProj π)).isClosed_preimage.mp (by
    rw [exceptional_baseChange_algClosed canon lcd hD (.of_hasPullback π (geomBase k))]
    exact badUnion_closed canon (lcd _) (hD.preimage (geomProj π).continuous))

lemma exceptional_ne_univ (hD : IsClosed D) (hD' : D ≠ Set.univ) (hl : GeomLogGeneral π D) :
    exceptional π D ≠ Set.univ := by
  intro h
  refine badUnion_ne_univ canon (lcd _) (hD.preimage (geomProj π).continuous)
    (fun e ↦ hD' ((geomProj π).surjective.preimage_injective e)) hl ?_
  rw [← exceptional_baseChange_algClosed canon lcd hD (.of_hasPullback π (geomBase k)),
    h, Set.preimage_univ]

end OAI.NumberTheory.Vojta.Geometry.Exceptional
