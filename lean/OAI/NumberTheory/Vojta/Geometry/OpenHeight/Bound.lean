module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import OAI.NumberTheory.Vojta.Geometry.OpenHeight.ClosedPoints
public import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
import OAI.NumberTheory.Vojta.Geometry.OpenHeight.GeometricComponents
import OAI.NumberTheory.Vojta.Geometry.OpenHeight.NoetherianDescent
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Noetherian

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.LineBundle
namespace OAI.NumberTheory.Vojta.Geometry
namespace OpenHeight

attribute [local instance] IsProjective.isProper

variable {K : Type} [Field K]
variable {X Y V : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X} {H : X.Line}

/-- The τ estimate, applied to a morphism to X via its image. -/
lemma qeff_aux {t : ℝ} (τ : GoodTau π D H t)
    {a b : ℕ} (hb : 0 < b) (hat : (a : ℝ) / b < t)
    [IsIntegral V] (f : V ⟶ X) [QuasiCompact f]
    (hpos : ∃ v w, f v ≠ f w) (hm : ∃ v, f v ∉ badUnion π D)
    (hf : Birat f.toImage) (hp : IsProjective (f ≫ π)) (hs : SNC (f ≫ π) (f ⁻¹' D)) :
    QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ b / (f.lineMap H) ^ a) := by
  have := isIntegral_image f
  have : Nontrivial f.image := by
    rw [← f.toImage_imageι] at hpos
    obtain ⟨v, w, h⟩ := hpos
    exact ⟨f.toImage v, f.toImage w, ne_of_apply_ne f.imageι h⟩
  have e : f.toImage ⁻¹' f.imageι ⁻¹' D = f ⁻¹' D := by
    change (f.toImage ≫ f.imageι) ⁻¹' D = _
    rw [f.toImage_imageι]
  obtain ⟨v, hv⟩ := hm
  rw [← f.toImage_imageι] at hv
  obtain ⟨h₁, h₂⟩ := τ.bound f.imageι
    (fun h => hv (h.symm.subset (Set.mem_univ (f.toImage v)))) f.toImage
    ⟨inferInstance, by rwa [f.toImage_imageι_assoc], hf, by rwa [f.toImage_imageι_assoc, e]⟩
  have := h₂.qeff a b hb (hat.trans_le h₁)
  rwa [f.toImage_imageι_assoc, f.toImage_imageι, e] at this

/-- Apply the geometric τ bound on a geometric component mapping onto V.
Its image has at least two points and meets the geometric open. -/
lemma qeff_ext (lp : CanonicalSpec)
    {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [IsProper π]
    {X' P : Scheme.{0}} {qX : X' ⟶ X} {π' : X' ⟶ Sp L}
    (sq : IsPullback qX π' π (Sp.map (algebraMap K L)))
    {t : ℝ} (τ : GoodTau π' (qX ⁻¹' D) (qX.lineMap H) t)
    {a b : ℕ} (hb : 0 < b) (hat : (a : ℝ) / b < t)
    [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i ⁻¹' qX '' badUnion π' (qX ⁻¹' D) ≠ Set.univ)
    {f : V ⟶ Y} (hf : Resolves (i ≫ π) (i ⁻¹' D) f)
    {q : P ⟶ V} {g : P ⟶ X'} (sq' : IsPullback q g (f ≫ i) qX) :
    QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ b / ((f ≫ i).lineMap H) ^ a) := by
  have pb := sq'.paste_vert sq
  rw [Category.assoc] at pb
  have := hf.integral
  have := hf.projective
  have := isNoetherian_of_finiteType (f ≫ i ≫ π)
  have := hf.snc.smooth
  obtain ⟨U, _, _, _⟩ := exists_component_geom pb
  -- Descend effectiveness from U.
  apply (qEff_baseChange_iff _ pb).mp
  apply qEff_of_component U.ι
  have e : (U.ι ≫ q) ≫ f ≫ i = (U.ι ≫ g) ≫ qX := by
    rw [Category.assoc, sq'.w, Category.assoc]
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    map_div, map_pow, map_pow,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, e,
    Scheme.Hom.comp_lineMap _ qX, MonoidHom.comp_apply]
  have eD : U.ι ⁻¹' q ⁻¹' (f ⁻¹' i ⁻¹' D) = (U.ι ≫ g) ⁻¹' qX ⁻¹' D := by
    change ((U.ι ≫ q) ≫ f ≫ i) ⁻¹' D = ((U.ι ≫ g) ≫ qX) ⁻¹' D
    rw [e]
  have hr := constRdim (f ≫ i ≫ π)
  have hs := hf.snc.baseChange pb
  have := hs.smooth
  have el := ((lp.logCanonical_precomp U.ι hs.nc (hr.baseChange pb)).trans
    ((lp.logCanonical_baseChange pb hf.snc.nc hr).pull U.ι)).symm
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap] at el
  rw [eD, ← Category.assoc U.ι g] at el
  rw [div_eq_mul_inv]
  rw [((el.pow b).mul (.refl _)).qEff_iff, ← div_eq_mul_inv]
  -- Check the geometric image of U in X' qualifies.
  have := IsProper.of_comp f (i ≫ π)
  have := MorphismProperty.of_isPullback (P := @QuasiCompact) sq' inferInstance
  have := hf.birat.surjective
  have lifts (y : Y) : ∃ u, qX ((U.ι ≫ g) u) = i y := by
    obtain ⟨u, rfl⟩ := ((U.ι ≫ q) ≫ f).surjective y
    refine ⟨u, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← e]
    rfl
  apply qeff_aux τ hb hat
  · obtain ⟨y, z, h⟩ := exists_pair_ne Y
    obtain ⟨u, hu⟩ := lifts y
    obtain ⟨v, hv⟩ := lifts z
    exact ⟨u, v, ne_of_apply_ne qX (by rw [hu, hv]; exact i.isClosedEmbedding.injective.ne h)⟩
  · obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hi
    obtain ⟨u, hu⟩ := lifts y
    exact ⟨u, fun h => hy ⟨_, h, hu⟩⟩
  · exact birat_component_toImage sq' hf.birat _
  · have := IsProjective.of_isPullback pb inferInstance
    have := IsProjective.of_isClosedImmersion U.ι
    rw [Category.assoc]; exact .comp _ _
  · rw [← eD, Category.assoc]
    exact (hf.snc.baseChange pb).precomp _

variable [NumberField K]

/-- Height comparison from Q-effectivity. -/
lemma lower (hs : HeightSpec) (π : X ⟶ Sp K) [IsProper π]
    {L : X.Line} {hL hH : X → ℝ}
    (hl : IsWeil L hL) (hh : IsWeil H hH)
    {a b : ℕ} (hb : 0 < b) (hq : QEff (L ^ b / H ^ a)) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z →
        (a : ℝ) / b * hH x.support + C ≤ hL x.support := by
  obtain ⟨n, hn, s, h, y, hy⟩ := hq
  obtain ⟨C, hC⟩ := hs.lower π (hs.pow (hs.div (hs.pow hl b) (hs.pow hh a)) n) h
  refine ⟨_, (X.unitOpen s).isOpen.isClosed_compl, ?_, C / (n * b), ?_⟩
  · rw [← Set.nonempty_compl, compl_compl]
    exact ⟨y, h.mem_unitOpen.mpr hy⟩
  · intro F _ _ x hx
    specialize hC x (Scheme.isUnit_of_mem_unitOpen (Set.notMem_compl_iff.mp hx))
    field_simp
    linarith only [hC]

lemma between {c t : ℝ} (hc : 0 < c) (hct : c < t) :
    ∃ a b : ℕ, 0 < b ∧ c < (a : ℝ) / b ∧ (a : ℝ) / b < t := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hct
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr (show 0 ≤ q by
    exact_mod_cast (hc.trans hq).le))
  rw [Rat.cast_def, ha, Int.cast_natCast] at hq hq'
  exact ⟨a, q.den, q.den_pos, hq, hq'⟩

omit [NumberField K] in
lemma subset : D ⊆ exceptional π D := by
  intro x hx
  obtain ⟨y, rfl⟩ := (geomProj π).surjective x
  exact ⟨y, .inl hx, rfl⟩

end OpenHeight

open OpenHeight
attribute [local instance] IsProjective.isProper

public theorem openHeightBound_of_truncatedBound (A : ClosedPointTruncatedBound) (hs : HeightSpec) (cs : CountSpec)
    (ts : PositiveGeometricThreshold) (lp : CanonicalSpec) : ClosedPointOpenHeightBound := by
  intro K _ _ X π _ _ _ D hD hD' hl H hamp hH hh M r hr c hc hct
  have := isNoetherian_of_finiteType π
  obtain ⟨a, b, hb, hca, hat⟩ := between hc hct
  apply globalize_bound
  intro Y _ _ i _ hi
  obtain ⟨V, f, hf⟩ := exists_resolves (i ≫ π) (hD.preimage i.continuous)
    (fun h => hi <| Set.univ_subset_iff.mp
      (h.symm.subset.trans (Set.preimage_mono OpenHeight.subset)))
  refine ⟨V, f, hf.birat, ?_⟩
  have hq := qeff_ext lp (IsPullback.of_hasPullback π (geomBase K))
    (ts π D hD hD' hl H hamp) hb hat i hi hf (.of_hasPullback _ _)
  have := hf.integral
  have := hf.projective
  have := hf.snc.smooth
  have hB : Big ((f ≫ i).lineMap H) := by
    have := isNoetherian_of_finiteType (i ≫ π)
    have := IsProper.of_comp f (i ≫ π)
    rw [Scheme.Hom.comp_lineMap]
    exact (hamp.pull_affine i).big.pull_birat hf.birat
  obtain ⟨hL, hL'⟩ := hs.exists_height (f ≫ i ≫ π) (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D))
  have hp := hs.pull hh (f ≫ i)
  obtain ⟨Z, hz, hn, C₁, L⟩ := lower hs (f ≫ i ≫ π) hL' hp hb hq
  obtain ⟨N, -⟩ := cs.model (f ≫ i ≫ π) M.S
  obtain ⟨Z', hz', hn', hΔ, C₂, U⟩ :=
    A _ _ hf.snc.nc N _ hB _ _ hL' hp r hr _ (sub_pos.mpr hca)
  obtain ⟨C₃, E⟩ := cs.pull M N (f ≫ i) hD
  refine ⟨Z ∪ Z', hz.union hz', ?_, C₂ + C₃ - C₁, ?_⟩
  · intro h
    have := isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ V).2 Z Z' hz hz' h.symm.subset
    rw [Set.univ_subset_iff, Set.univ_subset_iff] at this
    exact this.elim hn hn'
  intro F _ _ v _ hv hF
  specialize L v (fun h => hv (.inl h))
  specialize U v (fun h => hv (.inr h)) hF
  specialize E v (fun h => hv (.inr (hΔ h)))
  change |N.count (f ⁻¹' i ⁻¹' D) v - _| ≤ _ at E
  linarith only [L, U, (abs_le.mp E).2]

end OAI.NumberTheory.Vojta.Geometry
