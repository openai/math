module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Deep.PBC.Chow
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-!
# Existence of projective resolutions, with boundary

`exists_resolves` is used throughout (including A to handle nonprojective
proper varieties). Use the Chow lemma projective modification from
`Transcendence.Deep.PBC`, followed by two applications of
`Transcendence.Geo` resolution in characteristic zero: first to obtain
a smooth projective model, then again to resolve the inverse image of D
(using its open complement as input). Doing this in two steps gives SNC even for boundaries of
arbitrary codimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {k : Type} [Field k]

lemma integral_of_denseOpen [IsIntegral X] (U : X.Opens) (h : Dense (U : Set X)) :
    IsIntegral (U : Scheme) := by
  have : Nonempty (U : Scheme) := h.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion U.ι

public lemma chow (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p := by
  obtain ⟨Y, p, U, j, -, hd, hpb, _, _, -, -, hp⟩ := BoxProjective.chow π
  have := integral_of_denseOpen U hd
  refine ⟨Y, p, isIntegral_of_schemeDominant j, hp.isProjective, _, j, ?_, inferInstance, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  · rw [hpb.w, Category.id_comp, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩

variable [CharZero k]

lemma modification (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π] (U : X.Opens)
    (hd : Dense (U : Set X)) (hs : Smooth (U.ι ≫ π)) :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p ∧
      U ≤ isoLocus p ∧ Smooth (p ≫ π) ∧ SNC (p ≫ π) (p ⁻¹' (U : Set X)ᶜ) := by
  have := IsProjective.isQuasiProjective π
  have := Resolution.assemblyStep
  have := integral_of_denseOpen U hd
  obtain ⟨M, p, hp⟩ := Resolution.resolve U.ι π hs
  have : IsDominant M.j := ⟨M.dense⟩
  have := Smooth.isReduced M.π
  have := irreducibleSpace_of_isDominant M.j
  refine ⟨M.Y, p, isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  have hproj : IsProjective M.π := hp.projective_comp inferInstance
  have : IsProper (p ≫ π) := hp.over.symm ▸ IsProjective.isProper M.π
  have := IsSeparated.of_comp p π
  rw [hp.over]
  refine ⟨hproj, ⟨_, M.j, inferInstance, inferInstance, ?_⟩,
    ?_, inferInstance, _, M.V, M.snc, ?_⟩
  · rw [hp.comm, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩
  · exact fun _ hx => range_subset_isoLocus_of_dominant_section hp.comm
      (U.range_ι.symm.subset hx)
  · intro y
    rw [Set.preimage_compl, ← U.range_ι, hp.preimage, Set.mem_compl_iff, M.range]
    simp

attribute [local instance] IsProjective.isProper

/-- For projective X, we may also require that the resolution is isomorphic over
the smooth locus off D. -/
public theorem exists_resolves_projective (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩)) := by
  have := IsProjective.isProper π
  have hs : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq π.smoothLocus.ι π]
    exact top_unique fun x _ => x.2
  obtain ⟨Y, p, _, _, hb, hi, _, -⟩ :=
    modification π _ π.dense_smoothLocus_of_perfectField hs
  have := hb.isDominant
  let U : Y.Opens := ⟨_, hD.isOpen_compl.preimage p.continuous⟩
  have hd : Dense (U : Set Y) :=
    U.isOpen.dense (p.denseRange.exists_mem_open hD.isOpen_compl (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hZ, hq, hb', hi', -, hn⟩ :=
    modification (p ≫ π) U hd inferInstance
  refine ⟨Z, q ≫ p, ⟨hZ, (Category.assoc q p π).symm ▸ hq, hb'.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    rwa [show (U : Set Y) = (p ⁻¹' D)ᶜ from rfl, compl_compl] at hn
  · let W := π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩
    have : IsIso (p ∣_ W) := isIso_restrict_iff.mpr (inf_le_left.trans hi)
    have : IsIso (q ∣_ p ⁻¹ᵁ W) := isIso_restrict_iff.mpr (fun _ hx => hi' hx.2)
    change IsIso ((q ≫ p) ∣_ W)
    rw [morphismRestrict_comp]
    exact inferInstanceAs (IsIso (q ∣_ p ⁻¹ᵁ W ≫ p ∣_ W))

public theorem exists_resolves (π : X ⟶ Sp k) [IsIntegral X] [IsProper π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f := by
  obtain ⟨Y, p, _, _, hb⟩ := chow π
  have := hb.isDominant
  have hd : p ⁻¹' D ≠ Set.univ :=
    Set.nonempty_compl.mp (p.denseRange.exists_mem_open hD.isOpen_compl
      (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hq, -⟩ :=
    exists_resolves_projective (p ≫ π) (hD.preimage p.continuous) hd
  refine ⟨Z, q ≫ p, hq.integral, (Category.assoc q p π).symm ▸ hq.projective,
    hq.birat.comp hb, ?_⟩
  rw [Category.assoc]
  exact hq.snc

end OAI.NumberTheory.Vojta.Geometry
