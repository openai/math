module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.AffineSpace

/-! # Blowing up smooth centers

Local chart formula and compatibility with changing the parameter base.
The chart proof reduces by smooth pullback to affine space.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData} {p : Y ⟶ X}
  {f : X ⟶ S}

section

/-- Existence of a coordinate system related to a given tuple by
some blowup substitution. If `P`, required to be full coordinates. -/
private def BC {ι : Type*} (f : X ⟶ S) (x : X) (C : Set ι)
    (z : ι → X.Os x) (P : Prop) : Prop :=
  ∃ i ∈ C, ∃ w, blowCoords C i w = z ∧ f.Coord x w ∧ (P → f.Chart x w)

private lemma BC.precomp {ι : Type*} {C : Set ι} {g : Y ⟶ X} {y : Y} {P : Prop}
    {z : ι → X.Os (g y)} (h : BC f (g y) C z P)
    (hg : g.SmoothAt y) (he : P → g.EtaleAt y) :
    BC (g ≫ f) y C (g.mapOs y ∘ z) P := by
  obtain ⟨i,hi,w,rfl,hc,hf⟩ := h
  exact ⟨i,hi,_,funext fun j ↦ (map_blowCoords ..).symm,
    hc.precomp hg, fun hp ↦ (hf hp).precomp (he hp)⟩

private lemma BC.of_open {ι : Type*} {C : Set ι} (g : Y ⟶ X) [IsOpenImmersion g]
    (y : Y) {P : Prop} {z : ι → X.Os (g y)}
    (h : BC (g ≫ f) y C (g.mapOs y ∘ z) P) :
    BC f (g y) C z P := by
  have hg : Function.Bijective (g.mapOs y) := ConcreteCategory.bijective_of_isIso (g.stalkMap y)
  obtain ⟨i,hi,v,e,hc,hf⟩ := h
  obtain ⟨w,rfl⟩ := hg.2.comp_left v
  exact ⟨i,hi,w,funext fun j ↦ hg.1 ((map_blowCoords ..).trans (congrFun e j)),
    hc.of_open, fun hp ↦ (hf hp).of_open⟩

variable {n : Type u} [Finite n] {C : Set n}

private lemma bc_affineSpace {q : Y ⟶ 𝔸(n; S)}
    (h : (coordSpan S C).IsBlowup q) (y : Y) (P : Prop) :
    BC (q ≫ 𝔸(n; S) ↘ S) y C (fun j ↦ q.rawMap (raw S j) y) P := by
  obtain ⟨i,hi,x,rfl⟩ := h.exists_affineSpaceChart y
  apply BC.of_open (h.affineSpaceChart i hi) x
  rw [affineSpaceChart_fac_assoc, blow_over]
  refine ⟨i,hi,_,funext fun j ↦ ?_,(AffineSpace.chart x).coord,fun _ ↦ AffineSpace.chart x⟩
  rw [← blow_rawMap_apply, ← h.affineSpaceChart_fac i hi, Hom.comp_rawMap]
  rfl

end

variable {X' Y' : Scheme.{u}} {p' : Y' ⟶ X'}

def baseChangeMap (h : I.IsBlowup p) (g : X' ⟶ X) (h' : (I.comap g).IsBlowup p') :
    Y' ⟶ Y :=
  h.lift (p' ≫ g) (by rw [comap_comp]; exact h'.isCartier)

@[reassoc (attr := simp)]
lemma baseChangeMap_fac (h : I.IsBlowup p) (g : X' ⟶ X) (h' : (I.comap g).IsBlowup p') :
    h.baseChangeMap g h' ≫ p = p' ≫ g :=
  h.lift_fac ..

section

variable {n : Type u} [Finite n] {C : Set n}

private lemma bc_smooth (a : X ⟶ 𝔸(n; S)) [Smooth a]
    (h : ((coordSpan S C).comap a).IsBlowup p) (y : Y)
    (P : Prop) (ha : P → a.EtaleAt (p y)) :
    BC (p ≫ a ≫ 𝔸(n; S) ↘ S) y C
      (fun j ↦ (p ≫ a).rawMap (raw S j) y) P := by
  obtain ⟨Z,q,hq⟩ := (coordSpan S C).exists_isBlowup
  let b := hq.baseChangeMap a h
  have e : b ≫ q = p ≫ a := hq.baseChangeMap_fac ..
  have sq := (hq.isPullback h e).flip
  rw [← Category.assoc, ← e, Category.assoc]
  simp only [Hom.comp_rawMap]
  exact (bc_affineSpace hq (b y) P).precomp ((a.smoothAt _).baseChange sq)
    (fun hp ↦ (ha hp).baseChange sq)

lemma _root_.AlgebraicGeometry.Scheme.Hom.Coord.exists_affineSpace_ideal
    {x : X} (z : n → X.Raw)
    (hc : f.Coord x (fun j ↦ z j x)) (hz : ∀ j, X.RegAt x (z j))
    (hf : FGAt x I.stalk)
    (hI : I.stalk x = Ideal.span (Set.range fun j : C ↦ z j.val x)) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      (∀ j, a.rawMap (raw S j) = U.ι.rawMap (z j)) ∧
      I.comap U.ι = (coordSpan S C).comap a := by
  have e := hf.eventually_eq (fgAt_span (s := fun j : C ↦ z j.val) (fun _ ↦ hz _)) hI
  have r := eventually_all.mpr (fun j ↦ (hz j).eventually)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ((e.and r).and (hc.eventually z hz))
  obtain ⟨a,ha,ea,hz'⟩ := Hom.exists_affineSpace_on_of_coord (f := f) ⟨U,ho⟩ z
    (fun j _ hy ↦ (hU hy).1.2 j) (fun _ hy ↦ (hU hy).2)
  refine ⟨_,hx,a,ha,ea,hz',ext_stalk fun y ↦ ?_⟩
  rw [stalk_comap, stalk_comap_coordSpan, (@hU (Opens.ι ⟨U,ho⟩ y) y.2).1.1, Ideal.map_span, ← Set.range_comp]
  simp only [hz']
  rfl

private lemma bc_raw (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) (z : n → X.Raw)
    (hc : f.Coord (p y) (fun j ↦ z j (p y))) (hz : ∀ j, X.RegAt (p y) (z j))
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val (p y))) :
    BC (p ≫ f) y C (fun j ↦ p.rawMap (z j) y)
      (f.Chart (p y) (fun j ↦ z j (p y))) := by
  obtain ⟨U,hx,a,ha,ea,ez,e⟩ := hc.exists_affineSpace_ideal z hz hf hI
  let b := (p ⁻¹ᵁ U).ι
  let t : (p ⁻¹ᵁ U).toScheme := ⟨y,hx⟩
  let q := p ∣_ U
  have w : q ≫ U.ι = b ≫ p := (isPullback_morphismRestrict p U).w
  have hq : ((coordSpan S C).comap a).IsBlowup q := e ▸ h.restrict U
  have ex : U.ι (q t) = p y := by
    change (q ≫ U.ι) t = _
    rw [w]
    rfl
  have hae := (Hom.chart_iff_affineSpace U.ι a ea ez (q t)).mp
  rw [ex] at hae
  have hh := bc_smooth a hq t _ hae
  rw [ea, ← Category.assoc, w, Category.assoc] at hh
  simp only [Hom.comp_rawMap, RingHom.comp_apply, ez] at hh
  apply BC.of_open b t
  convert hh using 1
  funext j
  rw [← RingHom.comp_apply, ← Hom.comp_rawMap, w, Hom.comp_rawMap]
  rfl

private lemma bc_small (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : n → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    BC (p ≫ f) y C (p.mapOs y ∘ z) (f.Chart (p y) z) := by
  choose t ht et using fun j ↦ X.exists_regAt (z j)
  rw [← funext et] at hc hI ⊢
  exact bc_raw h y hf t hc ht hI

end

variable {ι : Type*} [Finite ι] {C : Set ι}

private lemma bc (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    BC (p ≫ f) y C (p.mapOs y ∘ z) (f.Chart (p y) z) := by
  let b := equivShrink.{u} ι
  let D := b.symm ⁻¹' C
  have := Finite.of_injective _ b.symm.injective
  have e : Set.range (fun j : C ↦ z j.val) =
      Set.range (fun j : D ↦ z (b.symm j.val)) := by
    ext
    constructor
    · rintro ⟨⟨j,hj⟩,rfl⟩
      exact ⟨⟨b j, by simpa [D]⟩, congrArg z (b.symm_apply_apply _)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨_,j.2⟩,rfl⟩
  obtain ⟨i,hi,w,ew,hw,hf'⟩ := bc_small (C := D) h y hf (hc.reindex b.symm)
    (hI.trans (congrArg Ideal.span e))
  refine ⟨b.symm i,hi,w ∘ b,funext fun j ↦ ?_,hw.reindex b,
    fun h0 ↦ (hf' (h0.reindex b.symm)).reindex b⟩
  obtain ⟨k,rfl⟩ := b.symm.surjective j
  have he : (b.symm k ∈ C ∧ b.symm k ≠ b.symm i) ↔ (k ∈ D ∧ k ≠ i) :=
    and_congr Iff.rfl (not_congr b.symm.injective.eq_iff)
  unfold blowCoords
  have hk := congrFun ew k
  unfold blowCoords at hk
  split
  · rw [ite_eq_left (he.mp ‹_›)] at hk
    simpa using hk
  · rw [ite_eq_right (he.not.mp ‹_›)] at hk
    simpa using hk

omit [Finite ι] in
lemma exceptional_of_blowCoords (y : Y) {z : ι → X.Os (p y)}
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val))
    {i : ι} (hi : i ∈ C) {w : ι → Y.Os y} (e : blowCoords C i w = p.mapOs y ∘ z) :
    (I.comap p).stalk y = Ideal.span {w i} := by
  rw [stalk_comap, hI, Ideal.map_span, ← Set.range_comp, ← span_blowCoords C hi w, e]
  rfl

/-- Coordinates at the center transform to coordinates on the blowup. -/
theorem exists_coord (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    ∃ i ∈ C, ∃ w, blowCoords C i w = p.mapOs y ∘ z ∧ (p ≫ f).Coord y w ∧
      (I.comap p).stalk y = Ideal.span {w i} := by
  obtain ⟨i,hi,w,e,hw,-⟩ := bc h y hf hc hI
  exact ⟨i,hi,w,e,hw,exceptional_of_blowCoords y hI hi e⟩

theorem exists_chart (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Chart (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    ∃ i ∈ C, ∃ w, blowCoords C i w = p.mapOs y ∘ z ∧ (p ≫ f).Chart y w ∧
      (I.comap p).stalk y = Ideal.span {w i} := by
  obtain ⟨i,hi,w,e,-,hw⟩ := bc h y hf hc.coord hI
  exact ⟨i,hi,w,e,hw hc,exceptional_of_blowCoords y hI hi e⟩

lemma exists_open (h : I.IsBlowup p) {y : Y} (hy : p y ∉ I.support) :
    ∃ V : Y.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ p) := by
  let U : X.Opens := ⟨I.support.carrierᶜ, I.support.isClosed.isOpen_compl⟩
  have := h.isIso_restrict U (fun _ hx ↦ hx)
  exact ⟨p ⁻¹ᵁ U,hy,by rw [← (isPullback_morphismRestrict p U).w]; infer_instance⟩

lemma etaleAt (h : I.IsBlowup p) {y : Y} (hy : p y ∉ I.support) : p.EtaleAt y := by
  obtain ⟨V,hv,hV⟩ := h.exists_open hy
  exact ((V.ι ≫ p).etaleAt ⟨y,hv⟩).of_open

lemma bijective_mapOs (h : I.IsBlowup p) {y : Y} (hy : p y ∉ I.support) :
    Function.Bijective (p.mapOs y) := by
  obtain ⟨V,hv,hV⟩ := h.exists_open hy
  let t : V.toScheme := ⟨y,hv⟩
  have b : Function.Bijective (V.ι.mapOs t) :=
    ConcreteCategory.bijective_of_isIso (V.ι.stalkMap t)
  have c : Function.Bijective (V.ι.mapOs t ∘ p.mapOs (V.ι t)) := by
    rw [← RingHom.coe_comp, ← Hom.comp_mapOs]
    exact ConcreteCategory.bijective_of_isIso ((V.ι ≫ p).stalkMap t)
  refine ⟨c.1.of_comp, fun x ↦ ?_⟩
  obtain ⟨z,e⟩ := c.2 (V.ι.mapOs t x)
  exact ⟨z,b.1 e⟩

lemma exceptional_coord (h : I.IsBlowup p) (hc : f.SmoothIdeal I) (y : Y)
    (hy : y ∈ (I.comap p).support) :
    ∃ a, (p ≫ f).Coord y (fun _ : Unit ↦ a) ∧ (I.comap p).stalk y = Ideal.span {a} := by
  rw [support_comap] at hy
  obtain ⟨n,_,z,hz,e⟩ := hc.coord (p y) hy
  replace e : I.stalk (p y) =
      Ideal.span (Set.range (z ∘ (Subtype.val : ↑(Set.univ : Set n) → n))) := by
    simpa [Set.range_comp] using e
  obtain ⟨i,-,w,-,hw,ew⟩ := h.exists_coord y (hc.fg.fgAt _) hz e
  exact ⟨w i, hw.restrict (Function.injective_of_subsingleton (fun _ ↦ i)), ew⟩

lemma smoothIdeal (h : I.IsBlowup p) (hc : f.SmoothIdeal I) :
    (p ≫ f).SmoothIdeal (I.comap p) where
  fg := h.isCartier.fg
  coord y hy := by
    obtain ⟨a,ha,e⟩ := h.exceptional_coord hc y hy
    exact ha.smoothIdeal_coord (by rw [Set.range_const, e])

lemma smoothAt (h : I.IsBlowup p) (hc : f.SmoothIdeal I)
    {y : Y} (hy : f.SmoothAt (p y)) : (p ≫ f).SmoothAt y := by
  by_cases he : y ∈ (I.comap p).support
  · exact (h.smoothIdeal hc).smoothAt he
  · rw [support_comap] at he
    exact (h.etaleAt he).smoothAt.comp hy

lemma smooth (h : I.IsBlowup p) (hc : f.SmoothIdeal I) [Smooth f] : Smooth (p ≫ f) :=
  Hom.smooth_iff_forall_smoothAt.mpr fun _ ↦ h.smoothAt hc (f.smoothAt _)

/-- Compatibility of blowup with arbitrary change of parameter base. -/
lemma baseChangeSmooth (h : I.IsBlowup p) (hc : f.SmoothIdeal I)
    {S' : Scheme.{u}} {f' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    {b : Y' ⟶ Y}
    (base : IsPullback g f' f t) (sq : IsPullback b p' p g) :
    (I.comap g).IsBlowup p' := by
  apply h.baseChange sq
  rw [← comap_comp, ← sq.w, comap_comp]
  refine ⟨h.isCartier.fg.comap b, fun y ↦ ?_⟩
  by_cases hy : y ∈ ((I.comap p).comap b).support
  · rw [support_comap] at hy
    obtain ⟨a,ha,e⟩ := h.exceptional_coord hc (b y) hy
    exact ⟨b.mapOs y a, (ha.baseChange (sq.paste_vert base)).mem_nonZeroDivisors (),
      by rw [stalk_comap, e, Ideal.map_span, Set.image_singleton]⟩
  · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hy
    rw [hy]
    exact PrincipalCartier.top

lemma isPullback_of_smoothIdeal (h : I.IsBlowup p) (hc : f.SmoothIdeal I)
    {S' : Scheme.{u}} {f' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    {b : Y' ⟶ Y}
    (base : IsPullback g f' f t) (h' : (I.comap g).IsBlowup p')
    (w : b ≫ p = p' ≫ g) : IsPullback b p' p g :=
  isPullback_of_snd (h.baseChangeSmooth hc base (.of_hasPullback ..)) h' w

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
