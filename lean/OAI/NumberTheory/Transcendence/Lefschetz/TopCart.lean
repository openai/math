module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Cartesian squares of spaces

`OAI.NumberTheory.Transcendence.TopCart` is a form of `IsPullback` convenient when working
with bare functions and concrete criteria. Includes the bridge for `TopCat`.
-/
@[expose] public section

open Set Function Topology Filter

namespace OAI.NumberTheory.Transcendence

variable {X Y Z W T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace T]

/-- Cartesian square of spaces; same orientation/conventions as `IsPullback`. -/
structure TopCart (f : X → Y) (g : X → Z) (j : Y → W) (q : Z → W) : Prop where
  comm x : j (f x) = q (g x)
  isEmbedding : IsEmbedding (fun x ↦ (f x, g x))
  lift (y : Y) (z : Z) (hyz : j y = q z) : ∃ x, f x = y ∧ g x = z
  continuous_j : Continuous j
  continuous_q : Continuous q

namespace TopCart

variable {f : X → Y} {g : X → Z} {j : Y → W} {q : Z → W}

section
variable (s : TopCart f g j q)
include s

lemma w : j ∘ f = q ∘ g := funext s.comm

lemma continuous_f : Continuous f := s.isEmbedding.continuous.fst
lemma continuous_g : Continuous g := s.isEmbedding.continuous.snd

lemma continuous_iff (k : T → X) :
    Continuous k ↔ Continuous (f ∘ k) ∧ Continuous (g ∘ k) :=
  s.isEmbedding.continuous_iff.trans ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ h.1.prodMk h.2⟩

lemma tendsto_iff {A : Type*} {k : A → X} {l : Filter A} {x : X} :
    Tendsto k l (𝓝 x) ↔ Tendsto (f ∘ k) l (𝓝 (f x)) ∧ Tendsto (g ∘ k) l (𝓝 (g x)) :=
  s.isEmbedding.tendsto_nhds_iff.trans
    ⟨fun h ↦ ⟨h.fst_nhds, h.snd_nhds⟩, fun h ↦ h.1.prodMk_nhds h.2⟩

lemma le_nhds {l : Filter X} {x : X} (hf : Tendsto f l (𝓝 (f x))) (hg : Tendsto g l (𝓝 (g x))) :
    l ≤ 𝓝 x :=
  tendsto_id'.mp (s.tendsto_iff.mpr ⟨hf, hg⟩)

lemma ext {x x' : X} (hf : f x = f x') (hg : g x = g x') : x = x' :=
  s.isEmbedding.injective (Prod.ext hf hg)

/-- Continuous lift. -/
noncomputable def glue (a : C(T, Y)) (b : C(T, Z)) (h : ∀ t, j (a t) = q (b t)) : C(T, X) where
  toFun t := (s.lift _ _ (h t)).choose
  continuous_toFun := (s.continuous_iff _).mpr
    ⟨a.continuous.congr fun t ↦ (s.lift _ _ (h t)).choose_spec.1.symm,
     b.continuous.congr fun t ↦ (s.lift _ _ (h t)).choose_spec.2.symm⟩

lemma f_glue (a : C(T, Y)) (b : C(T, Z)) (h) (t : T) :
    f (s.glue a b h t) = a t :=
  (s.lift _ _ (h t)).choose_spec.1

lemma g_glue (a : C(T, Y)) (b : C(T, Z)) (h) (t : T) :
    g (s.glue a b h t) = b t :=
  (s.lift _ _ (h t)).choose_spec.2

lemma flip : TopCart g f q j where
  comm x := (s.comm x).symm
  isEmbedding := (Homeomorph.prodComm _ _).isEmbedding.comp s.isEmbedding
  lift z y h := by obtain ⟨x, a, b⟩ := s.lift _ _ h.symm; exact ⟨x, b, a⟩
  continuous_j := s.continuous_q
  continuous_q := s.continuous_j

end

private lemma inducing (cf : Continuous f)
    (h : ∀ (x : X) (l : Filter X), Tendsto f l (𝓝 (f x)) → l ≤ 𝓝 x) : IsInducing f :=
  isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (map_le_iff_le_comap.mp (cf.tendsto x)) (h x _ map_comap_le)

lemma mk' (w : ∀ x, j (f x) = q (g x))
    (cf : Continuous f) (cg : Continuous g) (cj : Continuous j) (cq : Continuous q)
    (top : ∀ (x : X) (l : Filter X),
      Tendsto f l (𝓝 (f x)) → Tendsto g l (𝓝 (g x)) → l ≤ 𝓝 x)
    (ext : ∀ x x', f x = f x' → g x = g x' → x = x')
    (lift : ∀ y z, j y = q z → ∃ x, f x = y ∧ g x = z) : TopCart f g j q :=
  ⟨w, ⟨inducing (cf.prodMk cg) (fun x l h ↦ top x l h.fst_nhds h.snd_nhds),
    fun _ _ h ↦ ext _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)⟩,
    lift, cj, cq⟩

lemma pullback (cj : Continuous j) (cq : Continuous q) :
    TopCart (fun x : {p : Y × Z // j p.1 = q p.2} ↦ x.val.1)
      (fun x ↦ x.val.2) j q :=
  ⟨fun x ↦ x.2, IsEmbedding.subtypeVal,
    fun y z e ↦ ⟨⟨(y, z), e⟩, rfl, rfl⟩, cj, cq⟩

lemma of_isEmbedding (ef : IsEmbedding f) (eq : IsEmbedding q) (cj : Continuous j)
    (w : ∀ x, j (f x) = q (g x)) (h : j ⁻¹' range q ⊆ range f) : TopCart f g j q := by
  have cg := eq.continuous_iff.mpr ((cj.comp ef.continuous).congr w)
  refine ⟨w, .of_comp (ef.continuous.prodMk cg) continuous_fst ef, ?_, cj, eq.continuous⟩
  intro y z e
  obtain ⟨x, rfl⟩ := h (show j y ∈ range q from ⟨z, e.symm⟩)
  exact ⟨x, rfl, eq.injective ((w x).symm.trans e)⟩

lemma of_isHomeomorph (ef : IsHomeomorph f) (eq : IsHomeomorph q) (cj : Continuous j)
    (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q :=
  of_isEmbedding ef.isEmbedding eq.isEmbedding cj w (fun _ _ ↦ ef.surjective _)

lemma id_horiz (cj : Continuous j) : TopCart id j j id :=
  of_isHomeomorph .id .id cj fun _ ↦ rfl

lemma subtype (cj : Continuous j) (s : Set W) :
    TopCart (Subtype.val : j ⁻¹' s → Y)
      (fun x ↦ (⟨j x.val, x.property⟩ : s)) j Subtype.val :=
  of_isEmbedding .subtypeVal .subtypeVal cj (fun _ ↦ rfl) (by simp; exact fun _ h ↦ h)

section Pasting
variable {V : Type*} [TopologicalSpace V]
  {k : Y → T} {p : W → V} {r : T → V}

lemma paste_horiz (l : TopCart f g j q) (s : TopCart k j r p) :
    TopCart (k ∘ f) g r (p ∘ q) := by
  refine mk' (fun x ↦ (s.comm _).trans (congrArg p (l.comm x)))
    (s.continuous_f.comp l.continuous_f) l.continuous_g s.continuous_j
    (s.continuous_q.comp l.continuous_q) ?_ ?_ ?_
  · intro x _ hk hg
    refine l.le_nhds (s.tendsto_iff.mpr ⟨hk, ?_⟩) hg
    rw [l.w, l.comm]
    exact (l.continuous_q.tendsto _).comp hg
  · intro x x' hk hg
    exact l.ext (s.ext hk (by rw [l.comm, l.comm, hg])) hg
  · intro t z e
    obtain ⟨y, hy, hy'⟩ := s.lift t (q z) e
    obtain ⟨x, rfl, hx⟩ := l.lift y z hy'
    exact ⟨x, hy, hx⟩

lemma of_right (h : TopCart (k ∘ f) g r (p ∘ q)) (s : TopCart k j r p)
    (cq : Continuous q) (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q := by
  refine mk' w ((s.continuous_iff _).mpr
    ⟨h.continuous_f, (cq.comp h.continuous_g).congr fun x ↦ (w x).symm⟩)
    h.continuous_g s.continuous_g cq
    (fun _ _ hf ↦ h.le_nhds ((s.continuous_f.tendsto _).comp hf))
    (fun _ _ hf ↦ h.ext (congrArg k hf)) ?_
  intro y z e
  obtain ⟨x, hk, rfl⟩ := h.lift (k y) z ((s.comm y).trans (congrArg p e))
  exact ⟨x, s.ext hk ((w x).trans e.symm), rfl⟩

variable {b : Z → T}

lemma paste_vert (l : TopCart f g j q) (s : TopCart q b p r) :
    TopCart f (b ∘ g) (p ∘ j) r :=
  (l.flip.paste_horiz s.flip).flip

lemma of_bot (h : TopCart f (b ∘ g) (p ∘ j) r) (s : TopCart q b p r)
    (cj : Continuous j) (w : ∀ x, j (f x) = q (g x)) : TopCart f g j q :=
  (h.flip.of_right s.flip cj (fun x ↦ (w x).symm)).flip

end Pasting

/-! ## Properties stable under base change -/

section
variable (s : TopCart f g j q)
include s

lemma image_preimage (A : Set Z) : f '' (g ⁻¹' A) = j ⁻¹' (q '' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (s.comm x).symm⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨x, rfl, rfl⟩ := s.lift y z e.symm
    exact ⟨x, hz, rfl⟩

lemma range_f : range f = j ⁻¹' range q := by simpa using s.image_preimage univ

lemma surjective_f (h : Surjective q) : Surjective f := fun y ↦
  show y ∈ range f from s.range_f.symm ▸ h (j y)

lemma injective_f (h : Injective q) : Injective f := fun _ _ e ↦
  s.ext e (h (by rw [← s.comm, ← s.comm, e]))

lemma isInducing_f (h : IsInducing q) : IsInducing f := by
  refine inducing s.continuous_f (fun x _ hf ↦ s.le_nhds hf (h.tendsto_nhds_iff.mpr ?_))
  rw [← s.w, ← s.comm]
  exact (s.continuous_j.tendsto _).comp hf

lemma isEmbedding_f (h : IsEmbedding q) : IsEmbedding f :=
  ⟨s.isInducing_f h.isInducing, s.injective_f h.injective⟩

lemma isHomeomorph_f (h : IsHomeomorph q) : IsHomeomorph f :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨s.isEmbedding_f h.isEmbedding, s.surjective_f h.surjective⟩

lemma isHomeomorph_f_of_isEmbedding (h : IsEmbedding q) (h' : range j ⊆ range q) :
    IsHomeomorph f :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨s.isEmbedding_f h, fun y ↦ show y ∈ range f from s.range_f.symm ▸ h' ⟨y, rfl⟩⟩

lemma isClosedEmbedding_f (h : IsClosedEmbedding q) : IsClosedEmbedding f :=
  ⟨s.isEmbedding_f h.isEmbedding, s.range_f.symm ▸ h.isClosed_range.preimage s.continuous_j⟩

lemma isOpenEmbedding_f (h : IsOpenEmbedding q) : IsOpenEmbedding f :=
  ⟨s.isEmbedding_f h.isEmbedding, s.range_f.symm ▸ h.isOpen_range.preimage s.continuous_j⟩

lemma isLocalHomeomorph_f (h : IsLocalHomeomorph q) : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict] at h ⊢
  intro x
  obtain ⟨A, hA, e⟩ := h (g x)
  exact ⟨g ⁻¹' A, s.continuous_g.continuousAt hA,
    ((subtype s.continuous_g A).paste_horiz s).isOpenEmbedding_f e⟩

lemma isProperMap_f (h : IsProperMap q) : IsProperMap f := by
  refine isProperMap_iff_ultrafilter.mpr ⟨s.continuous_f, ?_⟩
  intro l y hy
  have ht : Tendsto (q ∘ g) (l : Filter X) (𝓝 (j y)) :=
    s.w ▸ (s.continuous_j.tendsto _).comp hy
  have ht' : Tendsto q (l.map g : Filter Z) (𝓝 (j y)) := tendsto_map'_iff.mpr ht
  obtain ⟨z, hz, hg⟩ := (isProperMap_iff_ultrafilter.mp h).2 ht'
  obtain ⟨x, rfl, rfl⟩ := s.lift y z hz.symm
  exact ⟨x, rfl, s.le_nhds hy hg⟩

lemma isSeparatedMap_f (h : IsSeparatedMap q) : IsSeparatedMap f := by
  intro x x' e ne
  obtain ⟨A, A', o, o', hx, hx', d⟩ := h (g x) (g x')
    (by rw [← s.comm, ← s.comm, e]) (fun e' ↦ ne (s.ext e e'))
  exact ⟨_, _, o.preimage s.continuous_g, o'.preimage s.continuous_g, hx, hx', d.preimage g⟩

lemma mem_nhds_iff {x : X} {A : Set X} :
    A ∈ 𝓝 x ↔ ∃ B ∈ 𝓝 (f x), ∃ C ∈ 𝓝 (g x), f ⁻¹' B ∩ g ⁻¹' C ⊆ A := by
  constructor
  · rw [s.isEmbedding.isInducing.nhds_eq_comap]
    rintro ⟨D, hD, h⟩
    obtain ⟨B, hB, C, hC, e⟩ := mem_nhds_prod_iff.mp hD
    exact ⟨_, hB, _, hC, fun _ h' ↦ h (e h')⟩
  · rintro ⟨_, hB, _, hC, e⟩
    exact mem_of_superset
      (inter_mem (s.continuous_f.continuousAt hB) (s.continuous_g.continuousAt hC)) e

lemma isOpenMap_f (h : IsOpenMap q) : IsOpenMap f := by
  intro A hA
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨B, hB, C, hC, e⟩ := s.mem_nhds_iff.mp (hA.mem_nhds hx)
  have : q '' C ∈ 𝓝 (j (f x)) := by rw [s.comm]; exact h.image_mem_nhds hC
  refine mem_of_superset (inter_mem hB (s.continuous_j.continuousAt this)) ?_
  rw [← s.image_preimage]
  rintro _ ⟨hy, x', hx', rfl⟩
  exact ⟨x', e ⟨hy, hx'⟩, rfl⟩

end

/-! ## Comparison of fiber products -/

lemma precomp_iff (s : TopCart f g j q) (k : T → X) :
    TopCart (f ∘ k) (g ∘ k) j q ↔ IsHomeomorph k := by
  constructor
  · intro h
    exact (h.of_right (p := q) s continuous_id (fun _ ↦ rfl)).isHomeomorph_f .id
  · intro h
    exact (of_isHomeomorph h .id s.continuous_g (fun _ ↦ rfl)).paste_horiz s

lemma glue_isHomeomorph_iff (s : TopCart f g j q)
    (a : C(T, Y)) (b : C(T, Z)) (h : ∀ t, j (a t) = q (b t)) :
    IsHomeomorph (s.glue a b h) ↔ TopCart a b j q := by
  rw [← s.precomp_iff, comp_def, comp_def,
    funext (s.f_glue a b h), funext (s.g_glue a b h)]

noncomputable def homeo (s : TopCart f g j q) :
    X ≃ₜ {p : Y × Z // j p.1 = q p.2} :=
  IsHomeomorph.homeomorph (fun x ↦ ⟨(f x, g x), s.comm x⟩)
    (((pullback s.continuous_j s.continuous_q).precomp_iff _).mp s)

lemma homeo_apply (s : TopCart f g j q) (x : X) :
    s.homeo x = ⟨(f x, g x), s.comm x⟩ := rfl

/-! ## Bridge for `TopCat` -/

open CategoryTheory Limits

universe u
variable {A B C D : TopCat.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}

lemma isPullback (s : TopCart a b c d) : IsPullback a b c d := by
  let l (t : PullbackCone c d) : t.pt ⟶ A := TopCat.ofHom
    (s.glue t.fst.hom t.snd.hom (ConcreteCategory.congr_hom t.condition))
  have la (t) : l t ≫ a = t.fst :=
    TopCat.ext (s.f_glue _ _ (ConcreteCategory.congr_hom t.condition))
  have lb (t) : l t ≫ b = t.snd :=
    TopCat.ext (s.g_glue _ _ (ConcreteCategory.congr_hom t.condition))
  refine IsPullback.of_isLimit' ⟨TopCat.ext s.comm⟩ (PullbackCone.IsLimit.mk _ l la lb ?_)
  intro t h ha hb
  exact TopCat.ext fun x ↦ s.ext
    (ConcreteCategory.congr_hom (ha.trans (la t).symm) x)
    (ConcreteCategory.congr_hom (hb.trans (lb t).symm) x)

lemma of_isPullback (h : IsPullback a b c d) : TopCart a b c d := by
  let U := TopCat.of {p : B × C // c p.1 = d p.2}
  let k : U ⟶ B := TopCat.ofHom ⟨_, continuous_subtype_val.fst⟩
  let r : U ⟶ C := TopCat.ofHom ⟨_, continuous_subtype_val.snd⟩
  have s : TopCart k r c d := pullback c.hom.continuous d.hom.continuous
  let e := h.isoIsPullback B C s.isPullback
  have ha : e.hom ≫ k = a := h.isoIsPullback_hom_fst B C s.isPullback
  have hb : e.hom ≫ r = b := h.isoIsPullback_hom_snd B C s.isPullback
  rw [← ha, ← hb]
  exact (s.precomp_iff _).mpr (TopCat.homeoOfIso e).isHomeomorph

lemma iff_isPullback : TopCart a b c d ↔ IsPullback a b c d :=
  ⟨isPullback, of_isPullback⟩

end TopCart
end OAI.NumberTheory.Transcendence
