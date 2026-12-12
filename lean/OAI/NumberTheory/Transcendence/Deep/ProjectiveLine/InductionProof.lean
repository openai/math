module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ObjectInduction
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Open
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.CategoryTheory.Limits.EpiMono

/-! # Resolution induction and SchFT induction, proofs

Reduce to affines by MV; then to reduced by closed immersion. Induct
on dimension, measured as a bound on `Order.height`. Take resolution
w.r.t. the dense smooth locus. The resolution and the center and
exceptional locus form an abstract blowup square, with both center
and exceptional locus of strictly smaller dimension.

For SchFT induction, we use a separate dimension induction in the smooth
case. Compactify smooth affine with SNC boundary. To remove a divisor of
the boundary it suffices to work locally; use tubular neighborhoods,
thereby reducing to the divisor itself and its product with the projective
line. The stabilization of `Open` ensures this is a reduction in dimension
despite having to cross with the projective line.

Here we take elementary dimension theory and smooth chart geometry as
separate assembly inputs.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace MVClosed

variable {S : Scheme.{0}} {X Y : SFT S} {P : SFT S → Prop}

lemma closed_surj (h : MVClosed P) (i : Y ⟶ X)
    [IsClosedImmersion i.hom] (hi : Function.Surjective i.hom)
    (hy : P Y) : P X := by
  refine h i i (𝟙 Y) (𝟙 Y) (.inl ⟨inferInstance, inferInstance, ?_⟩) ?_ hy hy hy
  · intro K _ x hx
    rw [i.hom.range_pt_support] at hx
    exact (hx (hi _)).elim
  · rw [SFT.id_hom]
    rw [← mono_iff_isPullback]
    infer_instance

lemma of_iso (h : MVClosed P) (i : Y ⟶ X) [IsIso i] (hy : P Y) : P X :=
  h.closed_surj i i.hom.surjective hy

variable [AlgebraicGeometry.IsNoetherian S]

lemma sup (h : MVClosed P) (U V : X.X.Opens)
    (hu : P (X.openSub U)) (hv : P (X.openSub V)) (hw : P (X.openSub (U ⊓ V))) :
    P (X.openSub (U ⊔ V)) :=
  h (X.openIncl le_sup_left) (X.openIncl le_sup_right)
    (X.openIncl inf_le_left) (X.openIncl inf_le_right)
    (.inr (.union U V)) (isPullback_opens_inf_le le_sup_left le_sup_right) hu hv hw

lemma affine [S.IsSeparated] (h : MVClosed P)
    (ha : ∀ U : X.X.Opens, IsAffineOpen U → P (X.openSub U)) : P X := by
  have : X.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from X.π]
    infer_instance
  let Q (U : X.X.Opens) := P (X.openSub U) ∧
    ∀ V : X.X.Opens, IsAffineOpen V → P (X.openSub (U ⊓ V))
  suffices q : Q ⊤ from h.of_iso (X.openImm ⊤) q.1
  refine compact_open_induction_on (P := Q) ⊤ isCompact_univ ?_ ?_
  · exact ⟨ha ⊥ (isAffineOpen_bot _), fun _ hV => ha _ ((isAffineOpen_bot _).inf hV)⟩
  · rintro U _ ⟨W, hW⟩ ⟨pU, p⟩
    change Q (U ⊔ W)
    refine ⟨h.sup U W pU (ha W hW) (p W hW), fun V hV => ?_⟩
    rw [inf_sup_right]
    refine h.sup _ _ (p V hV) (ha _ (hW.inf hV)) ?_
    rw [show (U ⊓ V) ⊓ (W ⊓ V) = U ⊓ (W ⊓ V) from by
      rw [inf_assoc, inf_eq_right.mpr inf_le_right]]
    exact p _ (hW.inf hV)

end MVClosed

namespace ResolutionInduction

variable {K : Type} [Field K]

/-- Dimension bound. -/
def Low (X : SchFT K) (n : ℕ) : Prop :=
  ∀ x : X.X, Order.height x < n

/-- Elementary FT dimension theory input. -/
class HeightFacts : Prop where
  bounded {K : Type} [Field K] (X : SchFT K) : ∃ n, Low X n
  open_height {K : Type} [Field K] {X Y : SchFT K}
    (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (x : X.X) : Order.height (f.hom x) = Order.height x

variable {X Y Z : SchFT K} {n : ℕ}

lemma height_le (f : X ⟶ Y) [IsImmersion f.hom] (x : X.X) :
    Order.height x ≤ Order.height (f.hom x) := by
  apply Order.height_le_height_apply_of_strictMono
  intro a b h
  have hs := (Scheme.le_iff_specializes.mp h.le).map f.hom.continuous
  exact lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs, fun le =>
    h.ne (f.hom.isEmbedding.injective ((Scheme.le_iff_specializes.mp le).antisymm hs).eq)⟩

lemma Low.of_immersion (h : Low Y n) (f : X ⟶ Y) [IsImmersion f.hom] :
    Low X n :=
  fun x => lt_of_le_of_lt (height_le f x) (h _)

lemma exists_ge_image (j : Y ⟶ X) (hj : DenseRange j.hom)
    (x : X.X) : ∃ y, x ≤ j.hom y := by
  let I := irreducibleComponents Y.X
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hir (i : I) : IsIrreducible i.val := i.property.1
  let y (i : I) := (hir i).genericPoint
  have sub : Set.range j.hom ⊆ ⋃ i, closure ({j.hom (y i)} : Set X.X) := by
    rintro _ ⟨z, rfl⟩
    let i : I := ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
    have hs : y i ⤳ z := (hir i).isGenericPoint_genericPoint_closure.specializes
      (subset_closure mem_irreducibleComponent)
    exact Set.mem_iUnion.mpr ⟨i, (hs.map j.hom.continuous).mem_closure⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (closure_minimal sub
    (isClosed_iUnion_of_finite fun _ => isClosed_closure) (hj x))
  exact ⟨_, Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hi)⟩

lemma Low.boundary [HeightFacts] (h : Low Y (n+1))
    (j : Y ⟶ X) [IsOpenImmersion j.hom] (hj : DenseRange j.hom)
    (i : Z ⟶ X) [IsClosedImmersion i.hom]
    (disjoint : ∀ z : Z.X, i.hom z ∉ Set.range j.hom) : Low Z n := by
  intro z
  obtain ⟨y, hy⟩ := exists_ge_image j hj (i.hom z)
  have hlt : i.hom z < j.hom y :=
    lt_iff_le_not_ge.mpr ⟨hy, fun le => disjoint z ⟨y,
      ((Scheme.le_iff_specializes.mp hy).antisymm (Scheme.le_iff_specializes.mp le)).eq⟩⟩
  have hb : Order.height (j.hom y) ≤ n := by
    rw [HeightFacts.open_height j, ← ENat.lt_add_one_iff (ENat.natCast_ne_top n),
      ← Nat.cast_succ]
    exact h y
  have hf : Order.height (i.hom z) < ⊤ :=
    lt_of_le_of_lt ((Order.height_mono hy).trans hb) (ENat.natCast_lt_top n)
  exact lt_of_le_of_lt (height_le i z)
    (lt_of_lt_of_le (Order.height_strictMono hlt hf) hb)

variable {U : SchFT K}

lemma excision (u : U ⟶ X) [IsOpenImmersion u.hom]
    (p : Y ⟶ X) [IsProper p.hom] (j : U ⟶ Y)
    (pb : IsPullback j.hom (𝟙 _) p.hom u.hom)
    (i : Z ⟶ X) [IsClosedImmersion i.hom]
    (hi : Set.range i.hom = (Set.range u.hom)ᶜ) :
    IsMVExcision i.hom p.hom := by
  refine .inl ⟨inferInstance, inferInstance, ?_⟩
  intro L _ x hx
  rw [i.hom.range_pt_support, Set.mem_preimage, hi, Set.mem_compl_iff, not_not,
    ← Scheme.pt.mem_range_pt_iff] at hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨j.hom.pt a, ?_, ?_⟩
  · change p.hom.pt _ = _
    rw [← Scheme.pt.pt_comp, pb.w, Category.id_comp]
  · intro b e
    have w : b.hom ≫ p.hom = a.hom ≫ u.hom := congrArg Scheme.pt.hom e
    have el := pb.lift_snd _ _ w
    rw [Category.comp_id] at el
    apply Scheme.pt.ext
    change b.hom = a.hom ≫ j.hom
    exact (pb.lift_fst _ _ w).symm.trans (congrArg (· ≫ j.hom) el)

variable {P : SchFT K → Prop}

lemma descend [HeightFacts] (mv : MVClosed P)
    (ih : ∀ Z, Low Z n → P Z)
    (hX : Low X (n+1)) (u : U ⟶ X) [IsOpenImmersion u.hom] (du : DenseRange u.hom)
    (p : Y ⟶ X) [IsProper p.hom]
    (j : U ⟶ Y) [IsOpenImmersion j.hom] (dj : DenseRange j.hom)
    (pb : IsPullback j.hom (𝟙 _) p.hom u.hom)
    (hY : P Y) : P X := by
  obtain ⟨Z, i, _, hi⟩ :
      ∃ (Z : SchFT K) (i : Z ⟶ X), IsClosedImmersion i.hom ∧
        Set.range i.hom = (Set.range u.hom)ᶜ := by
    exact ⟨_, X.closedImm (.vanishingIdeal u.hom.opensRange.compl), inferInstance, by
      rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl⟩
  have sq := SFT.pullback_hom i p
  have : IsClosedImmersion (pullback.snd i p).hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  have low := hX.of_immersion u
  have disj (z : Z.X) : i.hom z ∉ Set.range u.hom :=
    (show i.hom z ∈ (Set.range u.hom)ᶜ from hi ▸ Set.mem_range_self z)
  refine mv i p _ _ (excision u p j pb i hi) sq
    (ih _ (low.boundary u du i disj))
    hY (ih _ (low.boundary j dj (pullback.snd i p) ?_))
  rintro z ⟨x, e⟩
  apply disj ((pullback.fst i p).hom z)
  refine ⟨x, ?_⟩
  have h := pb.w
  rw [Category.id_comp] at h
  rw [← h, Scheme.Hom.comp_apply, e, ← Scheme.Hom.comp_apply, ← sq.w]
  rfl

lemma reduced [HeightFacts] [Resolution] [CharZero K]
    (mv : MVClosed P)
    (smooth : ∀ Y, Smooth Y.π → P Y)
    (ih : ∀ Z, Low Z n → P Z)
    [IsQuasiProjective X.π] [AlgebraicGeometry.IsReduced X.X]
    (hX : Low X (n+1)) : P X := by
  let U := X.π.smoothLocus
  have d : DenseRange (X.openImm U).hom := by
    rw [DenseRange, SFT.openImm_hom, Scheme.Opens.range_ι]
    exact X.π.dense_smoothLocus_of_perfectField
  obtain ⟨M, p, hp⟩ := Resolution.resolve U.ι X.π (by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact U.ι_preimage_self)
  have := hp.projective
  have := IsProjective.isProper p
  have : IsSFT p := {}
  have : IsSFT M.π := by rw [← hp.over]; infer_instance
  let Y : SchFT K := ⟨M.Y, M.π⟩
  let j : X.openSub U ⟶ Y := ⟨M.j, M.over⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion M.j)
  let f : Y ⟶ X := ⟨p, hp.over⟩
  have : IsProper f.hom := inferInstanceAs (IsProper p)
  exact descend mv ih hX (X.openImm U) d f j M.dense hp.isPullback (smooth Y M.snc.smooth)

lemma reduction (X : SchFT K) [IsAffine X.X] :
    ∃ (Y : SchFT K) (i : Y ⟶ X), IsClosedImmersion i.hom ∧ Function.Surjective i.hom ∧
      IsAffine Y.X ∧ AlgebraicGeometry.IsReduced Y.X := by
  let R := Γ(X.X, ⊤)
  let N := nilradical R
  have : _root_.IsReduced (CommRingCat.of (R ⧸ N)) :=
    (Ideal.isRadical_iff_quotient_reduced N).mp (by
      apply Ideal.radical_eq_iff.mp
      exact Ideal.radical_idem (I := (⊥ : Ideal R)))
  let p := Sp.map (Ideal.Quotient.mk N)
  have : IsClosedImmersion p :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hp : Function.Surjective p :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical (I := N) le_rfl).2
  let j := p ≫ X.X.isoSpec.inv
  have : IsClosedImmersion j := by dsimp [j]; infer_instance
  have : IsSFT j := {}
  exact ⟨⟨_, j ≫ X.π⟩, ⟨j, rfl⟩, ‹IsClosedImmersion j›,
    X.X.isoSpec.inv.surjective.comp hp,
    inferInstanceAs (IsAffine (Sp (R ⧸ N))),
    inferInstanceAs (AlgebraicGeometry.IsReduced (Sp (R ⧸ N)))⟩

lemma all_low [HeightFacts] [Resolution] [CharZero K]
    (mv : MVClosed P)
    (smooth : ∀ Y, Smooth Y.π → P Y)
    (n : ℕ) :
    ∀ X, Low X n → P X := by
  induction n with
  | zero =>
    intro X h
    have : IsEmpty X.X := ⟨fun x => by simpa using h x⟩
    exact smooth _ inferInstance
  | succ n ih =>
    intro X h
    apply mv.affine
    intro U hU
    have : IsAffine (X.openSub U).X := hU
    obtain ⟨Y, i, _, hi, _, _⟩ := reduction (X.openSub U)
    have := IsQuasiProjective.of_affine Y.π
    exact mv.closed_surj i hi
      (reduced mv smooth ih ((h.of_immersion (X.openImm U)).of_immersion i))

theorem assemblyStep [HeightFacts] [Resolution] : ResolutionInduction where
  complete P mv smooth X := by
    obtain ⟨n, h⟩ := HeightFacts.bounded X
    refine all_low mv ?_ n X h
    intro Y hY
    refine mv.affine ?_
    intro U hU
    refine smooth (Y.openSub U) ?_ hU
    change Smooth (U.ι ≫ Y.π)
    infer_instance

end ResolutionInduction

namespace SchFTInduction

open SchFTInductionHyp

/-- Elementary smooth dimension theory and chart description of snc. -/
class ChartFacts : Prop where
  lc {K : Type} [Field K] (X : SchFT K) [Smooth X.π] :
    Continuous X.π.rdim
  etale {K : Type} [Field K] {X Y : SchFT K}
    (f : X ⟶ Y) [Smooth Y.π] [Etale f.hom]
    (x : X.X) : X.π.rdim x = Y.π.rdim (f.hom x)
  chart {K : Type} [Field K] (X : SchFT K)
    {ι : Type} {D : ι → X.X.IdealSheafData} (snc : X.π.SNC D)
    (i : ι) (x : X.X) (hx : x ∈ (D i).support) :
    ∃ (T : SchFT K) (W : X.X.Opens) (f : W.toScheme ⟶ 𝔸(Unit; T.X)),
      Smooth T.π ∧ (∀ t, T.π.rdim t < X.π.rdim x) ∧
      x ∈ W ∧ Etale f ∧
      f ≫ 𝔸(Unit; T.X) ↘ T.X ≫ T.π = W.ι ≫ X.π ∧
      W.ι ⁻¹ᵁ (D i).support.compl =
        (W.toScheme).basicOpen (f.appTop (AffineSpace.coord T.X ()))

variable {K : Type} [Field K] {X Y : SchFT K} {n : ℕ}

lemma mv : MVClosed (S := Sp K) AllGood :=
  fun i f g j h pb hZ hY hW P hP =>
    hP.good_excision i f g j h.isExcision pb (hZ P hP) (hY P hP) (hW P hP)

/-- Bound on relative dimension. -/
def SmallDim (X : SchFT K) (n : ℕ) : Prop :=
  Smooth X.π ∧ ∀ x : X.X, X.π.rdim x < n

variable [ChartFacts]

lemma SmallDim.etale (h : SmallDim Y n) (f : X ⟶ Y) [Etale f.hom] :
    SmallDim X n :=
  have := h.1
  ⟨by rw [← f.over]; infer_instance, fun x => by rw [ChartFacts.etale f]; exact h.2 _⟩

lemma SmallDim.extend (h : SmallDim X n)
    (f : X ⟶ Y) [Etale f.hom] [Smooth Y.π] (d : DenseRange f.hom) :
    SmallDim Y n := by
  constructor
  · infer_instance
  · intro y
    have hc : IsClosed (Y.π.rdim ⁻¹' Set.Iio n) :=
      (isClosed_discrete _).preimage (ChartFacts.lc Y)
    exact closure_minimal (Set.range_subset_iff.mpr
      (fun x => show Y.π.rdim (f.hom x) < n by rw [← ChartFacts.etale f]; exact h.2 x))
        hc (d y)

lemma exists_smallDim (X : SchFT K) [Smooth X.π] :
    ∃ n, SmallDim X n := by
  obtain ⟨n, hn⟩ := (isCompact_range (ChartFacts.lc X)).bddAbove
  exact ⟨n+1, inferInstance, fun x => Nat.lt_succ_of_le (hn (Set.mem_range_self x))⟩

lemma removable_snc (ih : ∀ T : SchFT K, SmallDim T n → AllGood T)
    (h : SmallDim X (n+1)) {ι : Type} {D : ι → X.X.IdealSheafData}
    (snc : X.π.SNC D) :
    Removable X (⨅ i, (D i).support.compl) := by
  have := snc.finite
  apply removable_iInf
  intro i
  apply removable_local
  intro x hx
  obtain ⟨T, W, f, hT, ht, hx, _, e, w⟩ :=
    ChartFacts.chart X snc i x (not_not.mp hx)
  refine ⟨W, hx, ?_⟩
  rw [w]
  have small : SmallDim T n := ⟨hT, fun t =>
    (ht t).trans_le (Nat.lt_succ_iff.mp (h.2 x))⟩
  exact removable_chart (X := T) (Y := X.openSub W)
    (fun p _ => ih _ (small.etale p)) f e

lemma good_model (ih : ∀ T : SchFT K, SmallDim T n → AllGood T)
    (h : SmallDim X (n+1)) (M : Resolution.Model X.π) (hp : IsProjective M.π) :
    AllGood X := by
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let Y : SchFT K := ⟨M.Y, M.π⟩
  let j : X ⟶ Y := ⟨M.j, M.over⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion M.j)
  have : IsProjective Y.π := hp
  have : Smooth Y.π := M.snc.smooth
  rw [(removable_snc ih (h.extend j M.dense) M.snc).iff_good j ?_]
  · exact fun _ hP => hP.good_projective Y
  · rw [TopologicalSpace.Opens.coe_iInf]
    ext y
    rw [Set.mem_iInter]
    exact M.range y

lemma good_small [Resolution] [CharZero K] (n : ℕ) :
    ∀ X : SchFT K, SmallDim X n → AllGood X := by
  induction n with
  | zero =>
    intro X h
    have : IsEmpty X.X := ⟨fun x => Nat.not_lt_zero _ (h.2 x)⟩
    exact fun _ hP => hP.good_empty X
  | succ n ih =>
    intro X h
    apply mv.affine
    intro U hU
    have : IsAffine (X.openSub U).X := hU
    have := IsQuasiProjective.of_affine (X.openSub U).π
    have hw := h.etale (X.openImm U)
    obtain ⟨M, hp⟩ := Resolution.compactify (X.openSub U).π hw.1
    exact good_model ih hw M hp

lemma good [Resolution] [ResolutionInduction] [CharZero K] (X : SchFT K) :
    AllGood X := by
  refine ResolutionInduction.complete _ mv ?_ X
  intro Y h _
  obtain ⟨n, hn⟩ := exists_smallDim Y
  exact good_small _ _ hn

end SchFTInduction

theorem SchFTInduction.assemblyStep [SchFTInduction.ChartFacts]
    [Resolution] [ResolutionInduction] : SchFTInduction where
  complete P h _ _ f := h.of_good f (good _ P h) (good _ P h)

end OAI.NumberTheory.Transcendence
