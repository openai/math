module
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# A Chow lemma

An elementary Chow lemma for proper schemes (irreducible, or lifting one point)
with projectivity using only products of projective lines. Used for reductions to
two types of maps in comparison questions.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {S X Y D T : Scheme.{0}}

/-- Compositions of closed immersions and projective line projections. -/
public inductive BoxProjective : {X Y : Scheme.{0}} → (X ⟶ Y) → Prop
  | closed {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] : BoxProjective f
  | line (X : Scheme.{0}) : BoxProjective (ProjectiveLine.π X)
  | comp {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} :
      BoxProjective f → BoxProjective g → BoxProjective (f ≫ g)

namespace BoxProjective

public theorem isProjective {f : X ⟶ Y} (h : BoxProjective f) : IsProjective f := by
  induction h with
  | closed => exact .of_isClosedImmersion _
  | line => infer_instance
  | comp => infer_instance

public theorem isProper {f : X ⟶ Y} (h : BoxProjective f) : IsProper f :=
  h.isProjective.isProper _

local notation "L" => PSpace (Fin 2)

/-- Combine any finite tuple of maps to P¹ into one box. -/
lemma box {J : Type} [Finite J] (v : J → (D ⟶ L)) :
    ∃ (B : Scheme.{0}) (m : D ⟶ B) (p : J → (B ⟶ L)), (∀ i, m ≫ p i = v i) ∧
      ∀ X : Scheme.{0}, BoxProjective (prod.fst : X ⨯ B ⟶ _) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (e i)
    exact ⟨B, m, fun i => p (e.symm i), fun i => (hp _).trans (congrArg v (e.apply_symm_apply i)), h⟩
  | h_empty =>
    refine ⟨_, terminal.from _, PEmpty.elim, fun i => i.elim, fun X => .closed (Limits.prod.rightUnitor X).hom⟩
  | h_option ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (.some i)
    refine ⟨_, prod.lift m (v none), fun i => i.elim prod.snd (fun j => prod.fst ≫ p j), ?_, ?_⟩
    · rintro (_|j)
      · exact prod.lift_snd ..
      · exact (prod.lift_fst_assoc ..).trans (hp j)
    · intro X
      simpa only [ProjectiveLine.π, prod.associator_inv, prod.lift_fst_assoc,
        prod.lift_fst] using
        (closed (Limits.prod.associator X B L).inv).comp ((line _).comp (h X))

section Chart

variable {J : Type}

open ProjectiveLine

def mark (S : Scheme.{0}) (j : J) : 𝔸(J; S) ⟶ ProjectiveLine S :=
  ProjectiveLine.mk 0 (𝔸(J; S) ↘ S) (AffineSpace.coord S j)

lemma mark_lands (S : Scheme.{0}) (j : J) : Lands (mark S j) 0 :=
  lands_mk ..

lemma mark_ext {f g : X ⟶ 𝔸(J; S)}
    (hb : f ≫ 𝔸(J; S) ↘ S = g ≫ 𝔸(J; S) ↘ S)
    (h : ∀ j, f ≫ mark S j = g ≫ mark S j) : f = g := by
  refine AffineSpace.hom_ext hb fun j => ?_
  specialize h j
  rw [mark, comp_mk, comp_mk, mk_inj] at h
  exact h.2

lemma mark_lift (s : X ⟶ S) (p : J → (X ⟶ ProjectiveLine S))
    (hb : ∀ j, p j ≫ π S = s)
    (h : ∀ j, Lands (p j) 0) :
    ∃ m : X ⟶ 𝔸(J; S), m ≫ 𝔸(J; S) ↘ S = s ∧ ∀ j, m ≫ mark S j = p j := by
  refine ⟨AffineSpace.homOfVector s (fun j => (h j).coord), AffineSpace.homOfVector_over .., fun j => ?_⟩
  rw [mark, comp_mk, AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord, ← hb j]
  exact (h j).mk_coord

lemma denseFactor (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (g : X ⟶ Y) [Flat g] [Mono g] (l : D ⟶ X) (h : l ≫ g = d) :
    IsSchemeTheoreticallyDominant l :=
  .of_isPullback (pX := 𝟙 D) (f := d) (g := g)
    (.of_horiz_isIso_mono ⟨by rw [h, Category.id_comp]⟩)

/--
Suppose given a chart U in X/S with a closed embedding in affine space.
On Y over X, projective coordinates record this chart along the dense D.
Then Y→X is determined by these coordinates and base S whenever the
chart applies.
-/
lemma chart_ext [Finite J] (f : X ⟶ S) [IsSeparated f]
    {U : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (e : U ⟶ 𝔸(J; S)) [IsClosedImmersion e] (ef : e ≫ 𝔸(J; S) ↘ S = u ≫ f)
    (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (z : Y ⟶ X) (l : D ⟶ U) (hl : d ≫ z = l ≫ u)
    (p : J → (Y ⟶ ProjectiveLine S))
    (pb : ∀ j, p j ≫ π S = z ≫ f)
    (pl : ∀ j, d ≫ p j = l ≫ e ≫ mark S j)
    (a b : T ⟶ Y)
    (base : a ≫ z ≫ f = b ≫ z ≫ f)
    (eq : ∀ j, a ≫ p j = b ≫ p j)
    (c : T ⟶ U) (hc : a ≫ z = c ≫ u) :
    a ≫ z = b ≫ z := by
  -- Over U, coordinates agree
  have claim (j : J) : b ≫ p j = c ≫ e ≫ mark S j := by
    have := denseFactor d (pullback.fst z u) (pullback.lift _ _ hl) (pullback.lift_fst ..)
    have h : pullback.fst z u ≫ p j = pullback.snd z u ≫ e ≫ mark S j := by
      refine IsSchemeTheoreticallyDominant.ext (π S) ?_ (pullback.lift _ _ hl) ?_
      · rw [Category.assoc, pb, pullback.condition_assoc, Category.assoc, Category.assoc,
          mark, mk_π, ef]
      · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, pl]
    rw [← eq]
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using pullback.lift _ _ hc ≫= h

  -- Finite-coordinate locus, through which b factors
  let W : Y.Opens := ⨅ j, p j ⁻¹ᵁ chart S 0
  have lands (j : J) : Lands (W.ι ≫ p j) 0 := by
    intro x _
    have : W ≤ p j ⁻¹ᵁ chart S 0 := iInf_le _ j
    exact this x.2
  obtain ⟨m, mb, mp⟩ := mark_lift (W.ι ≫ z ≫ f) _ (fun j => by rw [Category.assoc, pb]) lands
  have factor {R : Scheme.{0}} (r : R ⟶ Y) (k : R ⟶ U)
      (h : ∀ j, r ≫ p j = k ≫ e ≫ mark S j)
      (hb : r ≫ z ≫ f = k ≫ u ≫ f) :
      ∃ r' : R ⟶ W, r' ≫ W.ι = r ∧ r' ≫ m = k ≫ e := by
    have hr : Set.range r ⊆ Set.range W.ι := by
      rw [W.range_ι, TopologicalSpace.Opens.coe_iInf]
      rintro _ ⟨x, rfl⟩
      apply Set.mem_iInter.mpr
      intro j
      change (r ≫ p j) x ∈ chart S 0
      rw [h]
      exact (mark_lands ..).mem _
    refine ⟨_, IsOpenImmersion.lift_fac _ _ hr, mark_ext ?_ fun j => ?_⟩
    · rw [Category.assoc, mb, IsOpenImmersion.lift_fac_assoc, hb, Category.assoc, ef]
    · rw [Category.assoc, mp, IsOpenImmersion.lift_fac_assoc, h, Category.assoc]
  obtain ⟨d', hd', hd⟩ := factor d l pl (by rw [← Category.assoc, hl, Category.assoc])
  obtain ⟨b', hb', hb⟩ := factor b c claim (by rw [← base, ← Category.assoc, hc, Category.assoc])

  -- W maps to U
  have := denseFactor d W.ι d' hd'
  obtain ⟨w, hw⟩ := IsSchemeTheoreticallyDominant.exists_lift d' m l e hd
  have hwz : W.ι ≫ z = w ≫ u := by
    refine IsSchemeTheoreticallyDominant.ext f ?_ d' ?_
    · rw [Category.assoc, ← mb, ← hw, Category.assoc, ef, Category.assoc]
    · have : l = d' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hd]
      rw [← Category.assoc, hd', hl, this, Category.assoc]
  have : c = b' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hb]
  rw [hc, this, Category.assoc, ← hwz, ← Category.assoc, hb']

end Chart

open ProjectiveLine

/-- Construction when d lands in all the members of a finite chart cover. -/
lemma build (f : X ⟶ S) [IsProper f] [IsAffine S]
    {ι : Type} [Finite ι] (U : ι → X.Opens) (aff : ∀ i, IsAffineOpen (U i))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (d : D ⟶ X) [QuasiCompact d] (land : ∀ i, Set.range d ⊆ ↑(U i)) :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (g : D ⟶ Y), g ≫ z = d ∧ QuasiCompact g ∧
      IsSchemeTheoreticallyDominant g ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have (i : ι) : IsAffine (U i) := aff i
  choose J fin e ef closedEmb using fun i => exists_isClosedImmersion_affineSpace ((U i).ι ≫ f)
  choose l hl using fun i => show ∃ l, l ≫ (U i).ι = d from
    ⟨_, IsOpenImmersion.lift_fac _ _ (by rw [Scheme.Opens.range_ι]; exact land i)⟩
  obtain ⟨B, m, p, hp, hB⟩ := box (fun ij : Σ i, J i =>
    l ij.1 ≫ e ij.1 ≫ mark S ij.2 ≫ prod.snd)
  have := (hB X).isProper
  have := (hB S).isProper
  let h := prod.lift d m
  have : QuasiCompact (h ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have := QuasiCompact.of_comp h prod.fst
  let z := h.imageι ≫ prod.fst
  have hz : h.toImage ≫ z = d := by rw [Scheme.Hom.toImage_imageι_assoc, prod.lift_fst]
  have bz : BoxProjective z := (.comp (.closed _) (hB X))
  refine ⟨_, z, h.toImage, hz, inferInstance, inferInstance, bz, ?_⟩
  have := bz.isProper
  let k := prod.lift (z ≫ f) (h.imageι ≫ prod.snd)
  have kf : k ≫ prod.fst = z ≫ f := prod.lift_fst ..
  have ks : k ≫ prod.snd = h.imageι ≫ prod.snd := prod.lift_snd ..
  have : IsProper (k ≫ prod.fst) := by rw [kf]; infer_instance
  suffices Mono k by
    have : IsClosedImmersion k := (IsClosedImmersion.iff_isProper_and_mono k).mpr
      ⟨IsProper.of_comp k prod.fst, this⟩
    rw [← kf]
    exact (.comp (.closed _) (hB S))
  constructor
  intro T a b eq
  rw [← cancel_mono h.imageι]
  refine prod.hom_ext ?_ ?_
  swap
  · rw [Category.assoc, Category.assoc, ← ks, ← Category.assoc, eq, Category.assoc]
  rw [Category.assoc, Category.assoc]
  change a ≫ z = b ≫ z
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨i, hi⟩ := cov ((a ≫ z) t)
  refine ⟨(a ≫ z) ⁻¹ᵁ U i, hi, ?_⟩
  let marks (j : J i) : h.image ⟶ ProjectiveLine S :=
    k ≫ prod.map (𝟙 _) (p ⟨i, j⟩)
  have mb (j : J i) : marks j ≫ π S = z ≫ f := by
    rw [π, Category.assoc, prod.map_fst, Category.comp_id, kf]
  rw [← Category.assoc _ a z, ← Category.assoc _ b]
  refine chart_ext f (U i).ι (e i) (ef i) h.toImage z (l i)
    (hz.trans (hl i).symm) marks mb ?_ _ _ ?_ ?_ ((a ≫ z) ∣_ U i) ?_
  · intro j
    refine ProjectiveLine.hom_ext ?_ ?_
    · rw [Category.assoc, mb, ← Category.assoc, hz, Category.assoc, Category.assoc,
        mark, mk_π, ef, ← Category.assoc, hl]
    · rw [Category.assoc, Category.assoc, prod.map_snd, ← Category.assoc k, ks,
        Category.assoc, Scheme.Hom.toImage_imageι_assoc, prod.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact hp ⟨i, j⟩
  · rw [← kf, Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · intro j
    dsimp only [marks]
    rw [Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · rw [morphismRestrict_ι, Category.assoc]

/--
A Chow lemma. Over an affine base, an irreducible proper scheme has a projective
modification, projective in the special way here, both absolutely (over the base)
and relatively. The isomorphism is over a dense open and the resulting open in Y
is schematically dense as well.
-/
public theorem chow (f : X ⟶ S) [IsProper f] [IsAffine S] [IrreducibleSpace X] :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (V : X.Opens) (g : (V : Scheme) ⟶ Y),
      IsAffineOpen V ∧ Dense (V : Set X) ∧ IsPullback g (𝟙 _) z V.ι ∧
      QuasiCompact g ∧ IsSchemeTheoreticallyDominant g ∧
      Surjective z ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  choose W aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let U (i : s) := W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  have h : genericPoint X ∈ ((⨅ i, U i : X.Opens) : Set X) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i =>
      (genericPoint_specializes i.val).mem_open (U i).isOpen (mem _)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset h
  have : IsAffine V := hV
  obtain ⟨Y, z, g, hg, qc, sch, bz, bz'⟩ := build f U (fun i => aff _) cov V.ι (fun i => by
    rw [V.range_ι]
    exact hVU.trans (show (⨅ i, U i) ≤ U i from iInf_le _ i))
  have := bz.isProper
  have dense := V.isOpen.dense ⟨_, hv⟩
  have : IsDominant (g ≫ z) := by
    rw [hg, isDominant_iff, DenseRange, V.range_ι]
    exact dense
  have := IsDominant.of_comp g z
  refine ⟨Y, z, V, g, hV, dense, ?_, qc, sch, ?_, bz, bz'⟩
  · refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simpa) ?_
    refine @IsClosedImmersion.of_comp _ _ _ _ (pullback.snd _ _) ?_ inferInstance
    rw [pullback.lift_snd]
    infer_instance
  · exact surjective_of_isDominant_of_isClosed_range z z.isClosedMap.isClosed_range

/-- Lift any field point to a box-projective Y (also the map to X is box-projective). -/
public theorem lift_point (f : X ⟶ S) [IsProper f] [IsAffine S] {K : Type} [Field K]
    (x : Sp K ⟶ X) :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (y : Sp K ⟶ Y), y ≫ z = x ∧
      BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  have hd := x.toImage.denseRange
  have : IrreducibleSpace x.image := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ x.toImage.continuous.continuousOn).closure
  obtain ⟨Y, z, V, g, -, dense, sq, -, -, -, hz, hz'⟩ := chow (x.imageι ≫ f)
  have h : Set.range x.toImage ⊆ Set.range V.ι := by
    rw [V.range_ι]
    obtain ⟨a, ha⟩ := hd.exists_mem_open V.isOpen dense.nonempty
    rintro _ ⟨b, rfl⟩
    rwa [Subsingleton.elim b a]
  refine ⟨Y, _, IsOpenImmersion.lift _ _ h ≫ g, ?_, hz.comp (.closed x.imageι), ?_⟩
  · rw [Category.assoc, sq.w_assoc, Category.id_comp, IsOpenImmersion.lift_fac_assoc,
      Scheme.Hom.toImage_imageι]
  · rwa [Category.assoc]

end BoxProjective

end AlgebraicGeometry
