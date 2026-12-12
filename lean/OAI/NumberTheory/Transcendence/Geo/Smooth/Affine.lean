module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace AffineSpace

/-- Standard coordinates as raw functions. -/
def raw (S : Scheme.{u}) (i : n) : 𝔸(n; S).Raw :=
  𝔸(n; S).rawOf ⊤ (coord S i)

lemma regOn_raw (S : Scheme.{u}) (i : n) : 𝔸(n; S).RegOn Set.univ (raw S i) :=
  Scheme.regOn_rawOf _ ⊤ (coord S i)

lemma regAt_raw (i : n) (x : 𝔸(n; S)) : 𝔸(n; S).RegAt x (raw S i) :=
  regOn_raw _ _ _ trivial

lemma raw_apply (i : n) (x : 𝔸(n; S)) :
    raw S i x = (𝔸(n; S).germOs ⊤ x trivial) (coord S i) :=
  Scheme.rawOf_apply _ (coord S i) trivial

lemma rawMap_apply (f : X ⟶ 𝔸(n; S)) (i : n) (x : X) :
    f.rawMap (raw S i) x = (X.germOs ⊤ x trivial) (f.appTop (coord S i)) := by
  rw [Scheme.Hom.rawMap_apply, raw_apply]
  exact f.mapOs_germOs ..

lemma hom_ext_raw {f g : X ⟶ 𝔸(n; S)}
    (he : f ≫ 𝔸(n; S) ↘ S = g ≫ 𝔸(n; S) ↘ S)
    (hr : ∀ i, f.rawMap (raw S i) = g.rawMap (raw S i)) :
    f = g :=
  hom_ext he fun i ↦ X.germOs_ext fun x _ ↦ by rw [← rawMap_apply, ← rawMap_apply, hr]

@[simp]
lemma rawMap_homOfVector (f : X ⟶ S) (v : n → Γ(X, ⊤)) (i : n) :
    (homOfVector f v).rawMap (raw S i) = X.rawOf ⊤ (v i) := by
  funext x
  rw [rawMap_apply, homOfVector_appTop_coord, X.rawOf_apply (v i) trivial]

@[simp]
lemma rawMap_map (f : S ⟶ T) (i : n) :
    (map n f).rawMap (raw T i) = raw S i :=
  rawMap_homOfVector ..

@[simp]
lemma rawMap_reindex {m : Type u} (e : m → n) (S : Scheme.{u}) (i : m) :
    (reindex e S).rawMap (raw S i) = raw S (e i) :=
  rawMap_homOfVector ..

section
variable (f : X ⟶ S) (z : n → X.Raw) (hz : ∀ i, X.RegOn Set.univ (z i))

/-- The morphism whose coordinates are given regular raw functions. -/
def homOfRaw (h : ∀ i, X.RegOn Set.univ (z i)) : X ⟶ 𝔸(n; S) :=
  homOfVector f fun i ↦ Scheme.RegOn.sectionOf (U := ⊤) (h i)

@[reassoc (attr := simp)]
lemma homOfRaw_over : homOfRaw f z hz ≫ 𝔸(n; S) ↘ S = f :=
  homOfVector_over ..

@[simp]
lemma rawMap_homOfRaw (i : n) :
    (homOfRaw f z hz).rawMap (raw S i) = z i := by
  funext x
  erw [rawMap_apply, homOfRaw, homOfVector_appTop_coord, Scheme.RegOn.germOs_sectionOf]

include hz in
lemma exists_hom_raw :
    ∃ a : X ⟶ 𝔸(n; S), a ≫ 𝔸(n; S) ↘ S = f ∧ ∀ i, a.rawMap (raw S i) = z i :=
  ⟨homOfRaw f z hz, homOfRaw_over .., rawMap_homOfRaw _ _ _⟩

end

section pt

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The point with given coordinates. -/
def pt (a : S.pt A) (v : n → A) : 𝔸(n; S).pt A :=
  ⟨homOfRaw a.hom (Sp.raw ∘ v) fun _ _ _ ↦ Sp.regAt_raw _ _⟩

@[simp]
lemma pt_over (a : S.pt A) (v : n → A) :
    (𝔸(n; S) ↘ S).pt (pt a v) = a :=
  Scheme.pt.ext (homOfRaw_over ..)

/-- Coordinates of a point. For local points prefer evaluation of `raw`. -/
def ptCoord (a : 𝔸(n; S).pt A) (i : n) : A :=
  Sp.global.symm (a.hom.appTop (coord S i))

lemma raw_ptCoord (a : 𝔸(n; S).pt A) (i : n) :
    Sp.raw (ptCoord a i) = a.hom.rawMap (raw S i) := by
  funext x
  rw [Sp.raw_eq_germ, ptCoord, RingEquiv.apply_symm_apply, rawMap_apply]

lemma pt_ext {a b : 𝔸(n; S).pt A}
    (h : (𝔸(n; S) ↘ S).pt a = (𝔸(n; S) ↘ S).pt b)
    (hc : ∀ i, ptCoord a i = ptCoord b i) :
    a = b :=
  Scheme.pt.ext (hom_ext_raw (congrArg Scheme.pt.hom h) fun i ↦ by
    rw [← raw_ptCoord, ← raw_ptCoord, hc])

@[simp]
lemma ptCoord_pt (a : S.pt A) (v : n → A) :
    ptCoord (pt a v) = v :=
  funext fun _ ↦ Sp.raw_injective ((raw_ptCoord ..).trans (rawMap_homOfRaw ..))

@[simp]
lemma pt_ptCoord (a : 𝔸(n; S).pt A) :
    pt ((𝔸(n; S) ↘ S).pt a) (ptCoord a) = a :=
  pt_ext (pt_over ..) fun i ↦ by rw [ptCoord_pt]

private lemma sp_rawMap (f : A →+* B) (a : A) :
    (Sp.map f).rawMap (Sp.raw a) = Sp.raw (f a) := by
  simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 _) f a

@[simp]
lemma ptCoord_map (a : 𝔸(n; S).pt A) (f : A →+* B) (i : n) :
    ptCoord (a.map f) i = f (ptCoord a i) := by
  apply Sp.raw_injective
  rw [raw_ptCoord, ← sp_rawMap, raw_ptCoord, Scheme.pt.hom_map,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply]

lemma pt_map (a : S.pt A) (v : n → A) (f : A →+* B) :
    (pt a v).map f = pt (a.map f) (f ∘ v) :=
  pt_ext (by simp) fun _ ↦ by simp

@[simp]
lemma ptCoord_pt_map (a : 𝔸(n; S).pt A) (f : S ⟶ T) (i : n) :
    ptCoord ((map n f).pt a) i = ptCoord a i := by
  apply Sp.raw_injective
  simp [raw_ptCoord, Scheme.pt.hom_pt]

@[simp]
lemma ptCoord_pt_reindex {m : Type u} (a : 𝔸(n; S).pt A) (e : m → n) (i : m) :
    ptCoord ((reindex e S).pt a) i = ptCoord a (e i) := by
  apply Sp.raw_injective
  simp [raw_ptCoord, Scheme.pt.hom_pt]

variable [IsLocalRing A]

lemma eval_raw (a : 𝔸(n; S).pt A) (i : n) :
    a.eval (raw S i) = ptCoord a i := by
  conv_lhs => rw [← Scheme.pt.pt_hom_id a]
  rw [Scheme.pt.eval_pt, ← raw_ptCoord, Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]

@[simp]
lemma eval_pt_raw (a : S.pt A) (v : n → A) (i : n) :
    (pt a v).eval (raw S i) = v i := by
  rw [eval_raw, ptCoord_pt]

lemma exists_pt_raw (a : S.pt A) (v : n → A) :
    ∃ b : 𝔸(n; S).pt A, (𝔸(n; S) ↘ S).pt b = a ∧ ∀ i, b.eval (raw S i) = v i :=
  ⟨pt a v, pt_over .., eval_pt_raw _ _⟩

lemma pt_ext_raw {a b : 𝔸(n; S).pt A}
    (h : (𝔸(n; S) ↘ S).pt a = (𝔸(n; S) ↘ S).pt b)
    (hc : ∀ i, a.eval (raw S i) = b.eval (raw S i)) :
    a = b :=
  pt_ext h fun i ↦ by simpa only [eval_raw] using hc i

end pt

variable [Finite n]

lemma chart (x : 𝔸(n; S)) : (𝔸(n; S) ↘ S).Chart x (fun i ↦ raw S i x) := by
  refine Scheme.Hom.chart_iff.mpr ⟨.of_lift (raw S) (Scheme.Hom.fpAt ..) ?_,
    Scheme.Hom.unramCoord_of_pt_ext (raw S) ?_⟩
  · intro A B _ _ _ _ p _ _ _ r a _ hr v hv
    exact ⟨pt r v, pt_ext_raw (by rw [Scheme.pt.pt_map, pt_over, hr])
      (fun i ↦ by rw [Scheme.pt.eval_map, eval_pt_raw, hv]),
      pt_over .., eval_pt_raw _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact pt_ext_raw

instance : Smooth (𝔸(n; S) ↘ S) :=
  Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x ↦ (chart x).smoothAt

lemma coord_iff (a : X ⟶ 𝔸(n; S)) (x : X) :
    (a ≫ 𝔸(n; S) ↘ S).Coord x (fun i ↦ a.rawMap (raw S i) x) ↔ a.SmoothAt x :=
  ⟨fun h ↦ h.smoothAt_of_comp (chart _),
    fun h ↦ (chart _).coord.precomp h⟩

lemma coord_iff_of_eq (a : X ⟶ 𝔸(n; S)) {x : X} {f : X ⟶ S} {z : n → X.Os x}
    (he : a ≫ 𝔸(n; S) ↘ S = f) (hz : ∀ i, a.rawMap (raw S i) x = z i) :
    f.Coord x z ↔ a.SmoothAt x := by
  rw [← he, ← funext hz, coord_iff]

lemma coord_iff_homOfRaw (f : X ⟶ S) (x : X) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn Set.univ (z i)) :
    f.Coord x (fun i ↦ z i x) ↔ (homOfRaw f z hz).SmoothAt x :=
  coord_iff_of_eq _ (homOfRaw_over ..) fun i ↦ by rw [rawMap_homOfRaw]

lemma coord_iff_homOfVector (f : X ⟶ S) (x : X) (z : n → Γ(X, ⊤)) :
    f.Coord x (fun i ↦ X.germOs ⊤ x trivial (z i)) ↔ (homOfVector f z).SmoothAt x :=
  coord_iff_of_eq _ (homOfVector_over ..) fun i ↦ by rw [rawMap_apply, homOfVector_appTop_coord]

lemma forall_coord_iff (a : X ⟶ 𝔸(n; S)) :
    (∀ x, (a ≫ 𝔸(n; S) ↘ S).Coord x (fun i ↦ a.rawMap (raw S i) x)) ↔ Smooth a := by
  simp only [coord_iff, Scheme.Hom.smooth_iff_forall_smoothAt]

lemma chart_iff (a : X ⟶ 𝔸(n; S)) (x : X) :
    (a ≫ 𝔸(n; S) ↘ S).Chart x (fun i ↦ a.rawMap (raw S i) x) ↔ a.EtaleAt x :=
  ⟨fun h ↦ h.etaleAt_of_comp (chart _),
    fun h ↦ (chart _).precomp h⟩

lemma chart_iff_of_eq (a : X ⟶ 𝔸(n; S)) {x : X} {f : X ⟶ S} {z : n → X.Os x}
    (he : a ≫ 𝔸(n; S) ↘ S = f) (hz : ∀ i, a.rawMap (raw S i) x = z i) :
    f.Chart x z ↔ a.EtaleAt x := by
  rw [← he, ← funext hz, chart_iff]

lemma chart_iff_homOfRaw (f : X ⟶ S) (x : X) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn Set.univ (z i)) :
    f.Chart x (fun i ↦ z i x) ↔ (homOfRaw f z hz).EtaleAt x :=
  chart_iff_of_eq _ (homOfRaw_over ..) fun i ↦ by rw [rawMap_homOfRaw]

lemma chart_iff_homOfVector (f : X ⟶ S) (x : X) (z : n → Γ(X, ⊤)) :
    f.Chart x (fun i ↦ X.germOs ⊤ x trivial (z i)) ↔ (homOfVector f z).EtaleAt x :=
  chart_iff_of_eq _ (homOfVector_over ..) fun i ↦ by rw [rawMap_apply, homOfVector_appTop_coord]

lemma forall_chart_iff (a : X ⟶ 𝔸(n; S)) :
    (∀ x, (a ≫ 𝔸(n; S) ↘ S).Chart x (fun i ↦ a.rawMap (raw S i) x)) ↔ Etale a := by
  simp only [chart_iff, Scheme.Hom.etale_iff_forall_etaleAt]

omit [Finite n] in
lemma SpecIso_inv_raw (R : Type u) [CommRing R] (i : n) :
    (SpecIso n (.of R)).inv.rawMap (raw _ i) = Sp.raw (MvPolynomial.X i) := by
  funext x
  rw [rawMap_apply, SpecIso_inv_appTop_coord, Sp.raw_eq_germ]
  rfl

end AffineSpace

namespace Sp

variable {R A : Type u} [CommRing R] [CommRing A] {ι : Type*}

lemma formallyEtale_ptOs (x : Sp R) :
    ((Sp R).ptOs x).toRingHom.FormallyEtale := by
  have he : ((Sp R).ptOs x).toRingHom =
      ((Sp R).germOs ⊤ x trivial).comp global.toRingHom :=
    RingHom.ext fun r ↦ (raw_apply r x).symm.trans (raw_eq_germ r x)
  rw [he]
  exact (RingHom.FormallyEtale.of_bijective global.bijective).comp
    ((isAffineOpen_top _).formallyEtale_germOs _)

lemma toRingHom_pt_ptOs (f : X ⟶ Sp R) (x : X) :
    (f.pt (X.ptOs x)).toRingHom =
      (f.mapOs x).comp ((Sp R).ptOs (f x)).toRingHom := by
  rw [Scheme.pt_ptOs, toRingHom_map]

lemma fp_map_iff (f : R →+* A) :
    LocallyOfFinitePresentation (map f) ↔ f.FinitePresentation :=
  HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)

lemma coord_iff {f : X ⟶ Sp R} {x : X} {z : ι → X.Os x} :
    f.Coord x z ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormalCoord z := by
  rw [toRingHom_pt_ptOs]
  have h := formallyEtale_ptOs (f x)
  exact ⟨fun c ↦ ⟨c.fpAt, c.formal.precomp h.formallySmooth⟩,
    fun ⟨p, c⟩ ↦ ⟨p, c.of_precomp h.formallyUnramified⟩⟩

lemma coord_map {f : R →+* A} {z : ι → A} (fp : f.FinitePresentation)
    (hf : f.FormalCoord z) (x : Sp A) :
    (map f).Coord x (fun i ↦ raw (z i) x) := by
  have := (fp_map_iff _).mpr fp
  refine coord_iff.mpr ⟨Scheme.Hom.fpAt .., ?_⟩
  rw [map_pt, toRingHom_pt]
  exact hf.postcomp (formallyEtale_ptOs x).formallySmooth

lemma chart_iff {f : X ⟶ Sp R} {x : X} {z : ι → X.Os x} :
    f.Chart x z ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormalChart z := by
  rw [toRingHom_pt_ptOs]
  have h := formallyEtale_ptOs (f x)
  exact ⟨fun c ↦ ⟨c.fpAt, c.formal.precomp h⟩,
    fun ⟨p, c⟩ ↦ ⟨p, c.of_precomp h.formallyUnramified⟩⟩

lemma chart_map {f : R →+* A} {z : ι → A} (fp : f.FinitePresentation)
    (hf : f.FormalChart z) (x : Sp A) :
    (map f).Chart x (fun i ↦ raw (z i) x) := by
  have := (fp_map_iff _).mpr fp
  refine chart_iff.mpr ⟨Scheme.Hom.fpAt .., ?_⟩
  rw [map_pt, toRingHom_pt]
  exact hf.postcomp (formallyEtale_ptOs x)

lemma chart_mvPolynomial {T : Type (max u v)} [CommRing T] {m : Type v} [Finite m]
    (x : Sp (MvPolynomial m T)) :
    (map MvPolynomial.C).Chart x (fun i ↦ raw (MvPolynomial.X i) x) :=
  chart_map (f := algebraMap T _) (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (RingHom.formalChart_X ..) x

end Sp

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

private lemma exists_open_reg {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y)
    [Finite ι] {z : ι → X.Raw} (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧ (∀ y ∈ U, P y) ∧ ∀ i, X.RegOn U (z i) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, X.RegAt y (z i) :=
    eventually_all.mpr fun i ↦ (hz i).eventually
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hp.and h)
  exact ⟨⟨U, ho⟩, hx, fun _ hy ↦ (hU hy).1, fun i _ hy ↦ (hU hy).2 i⟩

lemma exists_affineSpace_on (f : X ⟶ S) (U : X.Opens) {z : n → X.Raw}
    (hz : ∀ i, X.RegOn U (z i)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) :=
  AffineSpace.exists_hom_raw _ _ fun i y _ ↦ RegAt.map _ _ (hz i _ y.property)

lemma Coord.reindex {z : ι → X.Os x} (h : f.Coord x z) (e : κ ≃ ι) :
    f.Coord x (z ∘ e) :=
  h.restrict e.injective

lemma coord_reindex_iff {z : ι → X.Os x} (e : κ ≃ ι) :
    f.Coord x (z ∘ e) ↔ f.Coord x z :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.reindex e.symm,
    fun h ↦ h.reindex e⟩

lemma coord_iff_open (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (z : ι → X.Os (j y)) :
    f.Coord (j y) z ↔ (j ≫ f).Coord y (j.mapOs y ∘ z) :=
  ⟨fun h ↦ h.precomp (j.smoothAt y), fun h ↦ h.of_open⟩

lemma coord_iff_affineSpace [Finite n] (j : Y ⟶ X) [IsOpenImmersion j]
    (a : Y ⟶ 𝔸(n; S)) (he : a ≫ 𝔸(n; S) ↘ S = j ≫ f)
    {z : n → X.Raw} (hz : ∀ i, a.rawMap (AffineSpace.raw S i) = j.rawMap (z i))
    (y : Y) :
    f.Coord (j y) (fun i ↦ z i (j y)) ↔ a.SmoothAt y :=
  (coord_iff_open j y _).trans (AffineSpace.coord_iff_of_eq a he fun i ↦ congrFun (hz i) y)

private lemma Coord.eventually_aux [Finite n] {z : n → X.Raw} (hz : ∀ i, X.RegAt x (z i))
    (h : f.Coord x (fun i ↦ z i x)) :
    ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) := by
  obtain ⟨U, hx, -, hzU⟩ := exists_open_reg (eventually_true _) hz
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hzU
  have hyp := coord_iff_affineSpace U.ι a he ha
  exact Eventually.filter_mono (U.ι.isOpenEmbedding.isOpenMap.nhds_le ⟨x, hx⟩)
    (eventually_map.mpr (((hyp ⟨x, hx⟩).mp h).eventually.mono fun y ↦ (hyp y).mpr))

lemma Coord.eventually [Finite ι] (z : ι → X.Raw)
    (h : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) := by
  let e := (equivShrink.{u} ι).symm
  have := Finite.of_injective _ e.injective
  exact (eventually_aux (z := z ∘ e) (fun i ↦ hz _) (h.reindex e)).mono
    fun _ hy ↦ (coord_reindex_iff e).mp hy

lemma chart_reindex_iff {z : ι → X.Os x} (e : κ ≃ ι) :
    f.Chart x (z ∘ e) ↔ f.Chart x z :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.reindex e.symm,
    fun h ↦ h.reindex e⟩

lemma chart_iff_open (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (z : ι → X.Os (j y)) :
    f.Chart (j y) z ↔ (j ≫ f).Chart y (j.mapOs y ∘ z) :=
  ⟨fun h ↦ h.precomp (j.etaleAt y), fun h ↦ h.of_open⟩

lemma chart_iff_affineSpace [Finite n] (j : Y ⟶ X) [IsOpenImmersion j]
    (a : Y ⟶ 𝔸(n; S)) (he : a ≫ 𝔸(n; S) ↘ S = j ≫ f)
    {z : n → X.Raw} (hz : ∀ i, a.rawMap (AffineSpace.raw S i) = j.rawMap (z i))
    (y : Y) :
    f.Chart (j y) (fun i ↦ z i (j y)) ↔ a.EtaleAt y :=
  (chart_iff_open j y _).trans (AffineSpace.chart_iff_of_eq a he fun i ↦ congrFun (hz i) y)

private lemma Chart.eventually_aux [Finite n] {z : n → X.Raw} (hz : ∀ i, X.RegAt x (z i))
    (h : f.Chart x (fun i ↦ z i x)) :
    ∀ᶠ y in 𝓝 x, f.Chart y (fun i ↦ z i y) := by
  obtain ⟨U, hx, -, hzU⟩ := exists_open_reg (eventually_true _) hz
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hzU
  have hyp := chart_iff_affineSpace U.ι a he ha
  exact Eventually.filter_mono (U.ι.isOpenEmbedding.isOpenMap.nhds_le ⟨x, hx⟩)
    (eventually_map.mpr (((hyp ⟨x, hx⟩).mp h).eventually.mono fun y ↦ (hyp y).mpr))

lemma Chart.eventually [Finite ι] (z : ι → X.Raw)
    (h : f.Chart x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∀ᶠ y in 𝓝 x, f.Chart y (fun i ↦ z i y) := by
  let e := (equivShrink.{u} ι).symm
  have := Finite.of_injective _ e.injective
  exact (eventually_aux (z := z ∘ e) (fun i ↦ hz _) (h.reindex e)).mono
    fun _ hy ↦ (chart_reindex_iff e).mp hy

lemma exists_affineSpace_on_of_coord [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Coord y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, smooth_iff_forall_smoothAt.mpr (fun y ↦
    (coord_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

lemma Coord.exists_affineSpace_raw [Finite n] (z : n → X.Raw)
    (h : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
        ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨U, hx, hU, hzU⟩ := exists_open_reg (h.eventually z hz) hz
  exact ⟨U, hx, exists_affineSpace_on_of_coord U z hzU hU⟩

lemma Coord.exists_affineSpace [Finite n] {z : n → X.Os x} (h : f.Coord x z) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) ⟨x, hx⟩ = U.ι.mapOs ⟨x, hx⟩ (z i) := by
  choose t ht et using fun i ↦ X.exists_regAt (z i)
  rw [← funext et] at h ⊢
  obtain ⟨U, hx, a, ha, he, hc⟩ := h.exists_affineSpace_raw t ht
  exact ⟨U, hx, a, ha, he, fun i ↦ congrFun (hc i) _⟩

lemma exists_affineSpace_on_of_chart [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Chart y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, etale_iff_forall_etaleAt.mpr (fun y ↦
    (chart_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

lemma Chart.exists_affineSpace_raw [Finite n] (z : n → X.Raw)
    (h : f.Chart x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(n; S), Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
        ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨U, hx, hU, hzU⟩ := exists_open_reg (h.eventually z hz) hz
  exact ⟨U, hx, exists_affineSpace_on_of_chart U z hzU hU⟩

lemma Chart.exists_affineSpace [Finite n] {z : n → X.Os x} (h : f.Chart x z) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) ⟨x, hx⟩ = U.ι.mapOs ⟨x, hx⟩ (z i) := by
  choose t ht et using fun i ↦ X.exists_regAt (z i)
  rw [← funext et] at h ⊢
  obtain ⟨U, hx, a, ha, he, hc⟩ := h.exists_affineSpace_raw t ht
  exact ⟨U, hx, a, ha, he, fun i ↦ congrFun (hc i) _⟩

end Scheme.Hom

namespace Sp

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
open MvPolynomial

lemma smooth_map_iff : Smooth (map f) ↔ f.Smooth :=
  HasRingHomProperty.Spec_iff (P := @Smooth)

private lemma smooth_map_eval₂ [Finite n] (z : n → A)
    (h : ∀ x, (map f).Coord x (fun i ↦ raw (z i) x)) :
    (eval₂Hom f z).Smooth := by
  rw [← smooth_map_iff, Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Scheme.Hom.Coord.smoothAt_of_comp ?_ (chart_mvPolynomial _)
  rw [← map_comp, eval₂Hom_comp_C]
  convert h x using 1
  funext i
  change (map (eval₂Hom f z)).rawMap (raw (MvPolynomial.X i)) x = _
  simp [AffineSpace.sp_rawMap]

lemma etale_map_iff : Etale (map f) ↔ f.Etale :=
  HasRingHomProperty.Spec_iff (P := @Etale)

private lemma etale_map_eval₂ [Finite n] (z : n → A)
    (h : ∀ x, (map f).Chart x (fun i ↦ raw (z i) x)) :
    (eval₂Hom f z).Etale := by
  rw [← etale_map_iff, Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  refine Scheme.Hom.Chart.etaleAt_of_comp ?_ (chart_mvPolynomial _)
  rw [← map_comp, eval₂Hom_comp_C]
  convert h x using 1
  funext i
  change (map (eval₂Hom f z)).rawMap (raw (MvPolynomial.X i)) x = _
  simp [AffineSpace.sp_rawMap]

lemma _root_.RingHom.Etale.formallyEtale {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (h : f.Etale) : f.FormallyEtale := by
  let := f.toAlgebra
  have : Algebra.Etale R S := h
  exact inferInstanceAs (Algebra.FormallyEtale R S)

variable {ι : Type*} [Finite ι]

lemma forall_coord_map_iff (z : ι → A) :
    (∀ x, (map f).Coord x (fun i ↦ raw (z i) x)) ↔
      f.FinitePresentation ∧ f.FormalCoord z := by
  refine ⟨fun h ↦ ⟨(fp_map_iff _).mp (Scheme.Hom.fp_iff_forall_fpAt.mpr (fun x ↦
    (h x).fpAt)), ?_⟩, fun ⟨p, c⟩ ↦ coord_map p c⟩
  let e := equivShrink.{u} ι
  have := Finite.of_injective _ e.symm.injective
  have h' : f.FormalCoord (z ∘ e.symm) :=
    (smooth_map_eval₂ f _ (fun x ↦ (h x).reindex e.symm)).formallySmooth
  simpa [Function.comp_def] using h'.restrict e.injective

lemma forall_chart_map_iff (z : ι → A) :
    (∀ x, (map f).Chart x (fun i ↦ raw (z i) x)) ↔
      f.FinitePresentation ∧ f.FormalChart z := by
  refine ⟨fun h ↦ ⟨(fp_map_iff _).mp (Scheme.Hom.fp_iff_forall_fpAt.mpr (fun x ↦
    (h x).fpAt)), ?_⟩, fun ⟨p, c⟩ ↦ chart_map p c⟩
  let e := equivShrink.{u} ι
  have := Finite.of_injective _ e.symm.injective
  have h' : f.FormalChart (z ∘ e.symm) :=
    (etale_map_eval₂ f _ (fun x ↦ (h x).reindex e.symm)).formallyEtale
  simpa [Function.comp_def] using h'.reindex e

end Sp

namespace Scheme.Hom

variable {ι : Type*} {V : X.Opens} {U : S.Opens}

private lemma fromSpec_mapOs (hV : IsAffineOpen V)
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) (s : Γ(X, V)) :
    hV.fromSpec.mapOs x (X.germOs V _ hx s) = Sp.raw s x := by
  rw [mapOs_germOs, Sp.raw_eq_germ, hV.fromSpec_app_self, ConcreteCategory.comp_apply]
  erw [germOs_res]
  rfl

variable (f : X ⟶ S)

lemma coord_fromSpec_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V))
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) :
    f.Coord (hV.fromSpec x) (fun i ↦ X.germOs V _ hx (z i)) ↔
      (Sp.map (f.appLE U V e).hom).Coord x (fun i ↦ Sp.raw (z i) x) := by
  rw [coord_iff_open hV.fromSpec, ← hU.SpecMap_appLE_fromSpec f hV e]
  simp only [Function.comp_def, fromSpec_mapOs]
  exact ⟨fun h ↦ h.of_postcomp (etaleAt ..), fun h ↦ h.postcomp (smoothAt ..)⟩

lemma forall_coord_iff_affine [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V)) :
    (∀ x (hx : x ∈ V), f.Coord x (fun i ↦ X.germOs V x hx (z i))) ↔
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord z := by
  rw [← Sp.forall_coord_map_iff]
  constructor
  · intro h x
    have hx := hV.range_fromSpec.le (Set.mem_range_self x)
    exact (f.coord_fromSpec_iff hU hV e z x hx).mp (h _ hx)
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    exact (f.coord_fromSpec_iff hU hV e z y hx).mpr (h y)

lemma chart_fromSpec_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V))
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) :
    f.Chart (hV.fromSpec x) (fun i ↦ X.germOs V _ hx (z i)) ↔
      (Sp.map (f.appLE U V e).hom).Chart x (fun i ↦ Sp.raw (z i) x) := by
  rw [chart_iff_open hV.fromSpec, ← hU.SpecMap_appLE_fromSpec f hV e]
  simp only [Function.comp_def, fromSpec_mapOs]
  exact ⟨fun h ↦ h.of_postcomp (etaleAt ..), fun h ↦ h.postcomp (etaleAt ..)⟩

lemma forall_chart_iff_affine [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V)) :
    (∀ x (hx : x ∈ V), f.Chart x (fun i ↦ X.germOs V x hx (z i))) ↔
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalChart z := by
  rw [← Sp.forall_chart_map_iff]
  constructor
  · intro h x
    have hx := hV.range_fromSpec.le (Set.mem_range_self x)
    exact (f.chart_fromSpec_iff hU hV e z x hx).mp (h _ hx)
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    exact (f.chart_fromSpec_iff hU hV e z y hx).mpr (h y)

lemma forall_coord_iff_affine_raw [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → X.Raw) (hz : ∀ i, X.RegOn V (z i)) :
    (∀ x ∈ V, f.Coord x (fun i ↦ z i x)) ↔
      (f.appLE U V e).hom.FinitePresentation ∧
        (f.appLE U V e).hom.FormalCoord (fun i ↦ (hz i).sectionOf) := by
  rw [← forall_coord_iff_affine _ hU hV]
  simp only [RegOn.germOs_sectionOf]

variable {f} in
lemma Coord.exists_affine [Finite ι] {x : X} {z : ι → X.Os x} (h : f.Coord x z)
    (hU : IsAffineOpen U) (hfx : f x ∈ U) {W : X.Opens} (hx : x ∈ W) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U) (t : ι → Γ(X, V)),
      V ≤ W ∧ IsAffineOpen V ∧
      (∀ i, X.germOs V x hxV (t i) = z i) ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord t := by
  choose s hs es using fun i ↦ X.exists_regAt (z i)
  rw [← funext es] at h
  obtain ⟨T, hxT, hT, hsT⟩ := exists_open_reg (h.eventually s hs) hs
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ T ⊓ f ⁻¹ᵁ U from ⟨⟨hx, hxT⟩, hfx⟩)
  have hsV (i) : X.RegOn V (s i) := (hsT i).mono (fun _ hy ↦ (leV hy).1.2)
  exact ⟨V, hxV, leV.trans inf_le_right, fun i ↦ (hsV i).sectionOf,
    leV.trans (inf_le_left.trans inf_le_left), hV,
    (fun i ↦ by rw [RegOn.germOs_sectionOf, es]),
    (f.forall_coord_iff_affine_raw hU hV _ s hsV).mp (fun y hy ↦ hT y (leV hy).1.2)⟩

lemma forall_chart_iff_affine_raw [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → X.Raw) (hz : ∀ i, X.RegOn V (z i)) :
    (∀ x ∈ V, f.Chart x (fun i ↦ z i x)) ↔
      (f.appLE U V e).hom.FinitePresentation ∧
        (f.appLE U V e).hom.FormalChart (fun i ↦ (hz i).sectionOf) := by
  rw [← forall_chart_iff_affine _ hU hV]
  simp only [RegOn.germOs_sectionOf]

variable {f} in
lemma Chart.exists_affine [Finite ι] {x : X} {z : ι → X.Os x} (h : f.Chart x z)
    (hU : IsAffineOpen U) (hfx : f x ∈ U) {W : X.Opens} (hx : x ∈ W) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U) (t : ι → Γ(X, V)),
      V ≤ W ∧ IsAffineOpen V ∧
      (∀ i, X.germOs V x hxV (t i) = z i) ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalChart t := by
  choose s hs es using fun i ↦ X.exists_regAt (z i)
  rw [← funext es] at h
  obtain ⟨T, hxT, hT, hsT⟩ := exists_open_reg (h.eventually s hs) hs
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ T ⊓ f ⁻¹ᵁ U from ⟨⟨hx, hxT⟩, hfx⟩)
  have hsV (i) : X.RegOn V (s i) := (hsT i).mono (fun _ hy ↦ (leV hy).1.2)
  exact ⟨V, hxV, leV.trans inf_le_right, fun i ↦ (hsV i).sectionOf,
    leV.trans (inf_le_left.trans inf_le_left), hV,
    (fun i ↦ by rw [RegOn.germOs_sectionOf, es]),
    (f.forall_chart_iff_affine_raw hU hV _ s hsV).mp (fun y hy ↦ hT y (leV hy).1.2)⟩

end Scheme.Hom

end AlgebraicGeometry
