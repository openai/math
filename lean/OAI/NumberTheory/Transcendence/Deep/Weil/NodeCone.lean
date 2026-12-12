module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
public import OAI.NumberTheory.Transcendence.Deep.Et.Strict

/-!
# Weil pencil: local cone model

Wave 1 of 3 of resolving nodes (`NodeSpec.lean`):
* `IsNode` gives an étale chart over a quadric cone.
* Split off the chosen vertex after Hensel lifting.
Then we compute the blowup of the cone, and use these charts for resolution.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

variable {d : ℕ}

lemma map_quad {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : Coord d → A) : f (quad x) = quad (fun i => f (x i)) := by
  simp [quad]

lemma quad_apply {X : Scheme.{0}} (x : Coord d → X.Raw) (u : X) :
    quad x u = quad (fun i => x i u) :=
  map_quad (Pi.evalRingHom _ u) x

namespace Node

def equation (S : Scheme.{0}) (d : ℕ) : 𝔸(Coord d; S).IdealSheafData :=
  rawIdeal (quad (AffineSpace.raw S)) (by
    unfold quad
    apply (𝔸(Coord d; S).regOnSubring _).sum_mem
    exact fun _ _ => Scheme.RegOn.mul (AffineSpace.regOn_raw _ _) (AffineSpace.regOn_raw _ _))

/-- The quadric cone over `S`. -/
def cone (S : Scheme.{0}) (d : ℕ) : Scheme := (equation S d).subscheme

variable {S X T : Scheme.{0}}

def emb (S : Scheme.{0}) (d : ℕ) : cone S d ⟶ 𝔸(Coord d; S) := (equation S d).subschemeι

instance : IsClosedImmersion (emb S d) :=
  inferInstanceAs <| IsClosedImmersion (equation S d).subschemeι

lemma ker_emb : (emb S d).ker = equation S d := ker_subschemeι _

def proj (S : Scheme.{0}) (d : ℕ) : cone S d ⟶ S := emb S d ≫ 𝔸(Coord d; S) ↘ S

instance : IsSeparated (proj S d) := by unfold proj; infer_instance

lemma emb_le_ker (g : T ⟶ 𝔸(Coord d; S)) :
    (emb S d).ker ≤ g.ker ↔ quad (fun i => g.rawMap (AffineSpace.raw S i)) = 0 := by
  rw [ker_emb, ← comap_eq_bot_iff, ← le_bot_iff, le_iff_stalk]
  simp only [equation, comap_rawIdeal, stalk_rawIdeal, stalk_bot, map_quad,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_bot]
  exact (funext_iff).symm

lemma quad_emb : quad (fun i => (emb S d).rawMap (AffineSpace.raw S i)) = 0 :=
  (emb_le_ker _).mp le_rfl

def origin (S : Scheme.{0}) (d : ℕ) : S ⟶ 𝔸(Coord d; S) :=
  AffineSpace.homOfRaw (𝟙 S) (fun _ => 0) (fun _ => S.regOn_zero _)

@[simp]
lemma origin_proj : origin S d ≫ 𝔸(Coord d; S) ↘ S = 𝟙 S :=
  AffineSpace.homOfRaw_over ..

lemma raw_origin (i : Coord d) : (origin S d).rawMap (AffineSpace.raw S i) = 0 :=
  AffineSpace.rawMap_homOfRaw ..

section Helpers

variable {Y Z : Scheme.{0}} {i : X ⟶ Y}

lemma closedOfSection (f : Y ⟶ X) [IsSeparated f] (e : i ≫ f = 𝟙 _) :
    IsClosedImmersion i :=
  have : IsClosedImmersion (i ≫ f) := by rw [e]; infer_instance
  IsClosedImmersion.of_comp i f

lemma pbSection {g : X ⟶ Z} {f : Y ⟶ Z} [Mono f] (h : i ≫ f = g) :
    IsPullback i (𝟙 _) f g := by
  subst g
  exact .mk' (by simp) (fun _ _ _ _ h => (cancel_mono _).mp h) fun _ a b w =>
    ⟨b, (cancel_mono f).mp (by rw [w, Category.assoc]), by simp⟩

lemma kerPull {i' : T ⟶ Z} [IsClosedImmersion i']
    {a : X ⟶ T} {b : Y ⟶ Z} (sq : IsPullback i a b i') :
    i.ker = i'.ker.comap b := by
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    ker_fst_of_isClosedImmersion]

end Helpers

instance : IsClosedImmersion (origin S d) := closedOfSection _ origin_proj

/-- The vertex, a section over the base scheme. -/
def vertex (S : Scheme.{0}) (d : ℕ) : S ⟶ cone S d :=
  IsClosedImmersion.lift (emb S d) (origin S d) ((emb_le_ker _).mpr (by simp [raw_origin, quad]))

@[reassoc (attr := simp)]
lemma vertex_emb : vertex S d ≫ emb S d = origin S d :=
  IsClosedImmersion.lift_fac ..

@[reassoc (attr := simp)]
lemma vertex_proj : vertex S d ≫ proj S d = 𝟙 _ := by simp [proj]

instance : IsClosedImmersion (vertex S d) := closedOfSection _ vertex_proj

lemma ker_vertex :
    (vertex S d).ker = (AffineSpace.originIdeal S _).comap (emb S d) := by
  rw [kerPull (pbSection vertex_emb), AffineSpace.ker_origin _ origin_proj raw_origin]

/-! ### Shrinking so that equations hold -/

private lemma agreeAfterShrink [IsLocallyNoetherian X]
    {I J : X.IdealSheafData} {x : X} (h : I.stalk x = J.stalk x) :
    ∃ U : X.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := by
  obtain ⟨U, hU, op, hx⟩ :=
    mem_nhds_iff.mp ((I.fg.fgAt x).eventually_eq (J.fg.fgAt x) h)
  refine ⟨⟨U, op⟩, hx, ext_stalk fun y => ?_⟩
  rw [stalk_comap, stalk_comap]
  congr 1
  exact hU y.property

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private lemma ambientChart [IsLocallyNoetherian S] {f : X ⟶ S} {x : X} {v : Coord d → X.Os x}
    (h : f.Chart x v) (hn : ∀ i, ¬ IsUnit (v i)) {I : X.IdealSheafData}
    (hk : I.stalk x = Ideal.span {quad v}) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X) (g : U ⟶ 𝔸(Coord d; S)) (u : U),
      IsOpenImmersion j ∧ j u = x ∧ Etale g ∧
      g ≫ 𝔸(Coord d; S) ↘ S = j ≫ f ∧
      I.comap j = (emb S d).ker.comap g ∧
      g u ∈ (AffineSpace.originIdeal S _).support := by
  obtain ⟨U, hx, g, hg, hf, hv⟩ := h.exists_affineSpace
  let u : (U : Scheme) := ⟨x, hx⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ 𝔸(Coord d; S) ↘ S)
  have e : (I.comap U.ι).stalk u = ((emb S d).ker.comap g).stalk u := by
    have hker : ((emb S d).ker).stalk (g u) =
        Ideal.span {quad (fun i => AffineSpace.raw S i (g u))} := by
      rw [ker_emb, equation, stalk_rawIdeal, quad_apply]
    rw [stalk_comap, stalk_comap, hker]
    change (I.stalk x).map (U.ι.mapOs u) =
      (Ideal.span {quad (fun i => AffineSpace.raw S i (g u))}).map (g.mapOs u)
    rw [hk, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_quad, map_quad]
    have hv' (i) : (U.ι.mapOs u) (v i) = (g.mapOs u) (AffineSpace.raw S i (g u)) :=
      (hv i).symm.trans (g.rawMap_apply _ _)
    exact congrArg (fun t : Coord d → (U : Scheme).Os u => Ideal.span {quad t}) (funext hv')
  obtain ⟨V, hu, hV⟩ := agreeAfterShrink e
  refine ⟨_, V.ι ≫ U.ι, V.ι ≫ g, ⟨u, hu⟩, inferInstance, rfl, inferInstance,
    by rw [Category.assoc, Category.assoc, hf], by rw [comap_comp, comap_comp, hV], ?_⟩
  change g u ∈ _
  rw [mem_support_iff_stalk_ne_top, AffineSpace.stalk_originIdeal]
  refine ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (inferInstance : (IsLocalRing.maximalIdeal _).IsMaximal))
    (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩ h
  have : IsUnit (g.rawMap (AffineSpace.raw S i) u) := h.map (g.mapOs u)
  erw [hv, isUnit_map_iff] at this
  exact hn i this

variable {Z : Scheme.{0}}

lemma pbClosed (i : T ⟶ X) (g : X ⟶ S) (k : Z ⟶ S)
    [IsClosedImmersion i] [IsClosedImmersion k] (h : i.ker = k.ker.comap g) :
    ∃ f, IsPullback i f g k := by
  have le : k.ker ≤ (i ≫ g).ker := by
    rw [Scheme.Hom.ker_comp, le_map_iff_comap_le, h]
  exact ⟨IsClosedImmersion.lift _ _ le, isPullback_of_isClosedImmersion _ _ _ _
    (IsClosedImmersion.lift_fac ..).symm h.symm⟩

lemma memRange (i : T ⟶ X) [IsClosedImmersion i] (x : X) :
    x ∈ Set.range i ↔ x ∈ i.ker.support := by
  change _ ↔ x ∈ (i.ker.support : Set X)
  rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Open neighborhood étale over the cone. -/
lemma chart [IsLocallyNoetherian S] {p : Z ⟶ S} {a : Z} (h : IsNode d p a) :
    ∃ (T : Scheme.{0}) (j : T ⟶ Z) (g : T ⟶ cone S d) (t : T),
      IsOpenImmersion j ∧ j t = a ∧ Etale g ∧
      j ≫ p = g ≫ proj S d ∧ g t ∈ Set.range (vertex S d) := by
  obtain ⟨T, X, j, i, f, t, v, hj, rfl, hi, e, hc, hn, hk⟩ := h
  obtain ⟨U, k, g, u, hk, hu, hg, e', he, hm⟩ := ambientChart hc hn hk
  obtain ⟨y, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback u t hu
  obtain ⟨g', sq⟩ := pbClosed (pullback.fst k i) g (emb S d)
    (by rw [ker_fst_of_isClosedImmersion, he])
  refine ⟨_, pullback.snd k i ≫ j, g', y, inferInstance, rfl,
    MorphismProperty.of_isPullback sq hg, ?_, ?_⟩
  · rw [Category.assoc, e, ← pullback.condition_assoc, ← e', sq.w_assoc]
    rfl
  · rw [memRange, ker_vertex, support_comap]
    change emb S d (g' y) ∈ (AffineSpace.originIdeal S _).support
    rw [← Scheme.Hom.comp_apply, ← sq.w]
    exact hm

lemma pbOpen (i : T ⟶ X) (g : X ⟶ S) (k : Z ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion k] (h : g ⁻¹' Set.range k = Set.range i) :
    ∃ f, IsPullback i f g k := by
  have le : Set.range (i ≫ g) ⊆ Set.range k := by
    rintro _ ⟨x, rfl⟩
    change i x ∈ g ⁻¹' Set.range k
    rw [h]
    exact ⟨_, rfl⟩
  refine ⟨IsOpenImmersion.lift _ _ le,
    .mk' (IsOpenImmersion.lift_fac ..).symm (fun _ _ _ e _ => (cancel_mono _).mp e)
      fun _ a b w => ?_⟩
  have le : Set.range a ⊆ Set.range i := by
    rw [← h]
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, by rw [← Scheme.Hom.comp_apply, ← w]; rfl⟩
  exact ⟨IsOpenImmersion.lift _ _ le, IsOpenImmersion.lift_fac .., (cancel_mono k).mp (by
    rw [Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac_assoc, w])⟩

lemma openInClosed (i : T ⟶ X) (g : X ⟶ S) [IsOpenImmersion i] [IsClosedImmersion g] :
    ∃ (U : S.Opens) (f : T ⟶ U), IsPullback i f g U.ι := by
  obtain ⟨u, hu, hi⟩ := g.isClosedEmbedding.isInducing.isOpen_iff.mp i.isOpenEmbedding.isOpen_range
  exact ⟨⟨u, hu⟩, pbOpen _ _ _ (by rw [Scheme.Opens.range_ι]; exact hi)⟩

/-- Local cone chart split along the section, on an open containing the whole section. -/
def SplitChart (p : Z ⟶ S) (d : ℕ) (s : S ⟶ Z) (V : Set Z := Set.univ) : Prop :=
  ∃ (T : Scheme.{0}) (j : T ⟶ Z) (g : T ⟶ cone S d) (l : S ⟶ T),
    IsOpenImmersion j ∧ Set.range j ⊆ V ∧ l ≫ j = s ∧ Etale g ∧
    j ≫ p = g ≫ proj S d ∧ IsPullback l (𝟙 _) g (vertex S d)

variable {p : Z ⟶ S} {s : S ⟶ Z}

@[reassoc] lemma SplitChart.section_eq {V : Set Z} (h : SplitChart p d s V) :
    s ≫ p = 𝟙 _ := by
  obtain ⟨T, j, g, l, -, -, rfl, -, hf, sq⟩ := h
  rw [Category.assoc, hf, sq.w_assoc, vertex_proj, Category.id_comp]

lemma SplitChart.closed {V : Set Z} (h : SplitChart p d s V) [IsSeparated p] :
    IsClosedImmersion s := closedOfSection _ h.section_eq

lemma SplitChart.shrink (h : SplitChart p d s) (V : Z.Opens) (hs : Set.range s ⊆ V) :
    SplitChart p d s V := by
  obtain ⟨T, j, g, l, hj, -, rfl, hg, hf, sq⟩ := h
  let U := j ⁻¹ᵁ V
  have le : Set.range l ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hs (Set.mem_range_self (f := (l ≫ j)) x)
  refine ⟨_, U.ι ≫ j, U.ι ≫ g, IsOpenImmersion.lift _ _ le,
    inferInstance, ?_, IsOpenImmersion.lift_fac_assoc .., inferInstance,
    by rw [Category.assoc, hf, Category.assoc], ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact x.property
  · simpa using (pbSection (IsOpenImmersion.lift_fac _ _ le)).paste_vert sq

lemma split [IsLocallyNoetherian S]
    {a : Z} {b : S} (hb : IsStrictCenter b) (he : p a = b) (h : IsNode d p a) :
    ∃ s, SplitChart p d s ∧ s b = a := by
  obtain ⟨T, j, g, t, hj, rfl, hg, hf, ⟨y, hy⟩⟩ := chart h
  subst b
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, ← hy,
    ← Scheme.Hom.comp_apply, vertex_proj] at hb ⊢
  change IsStrictCenter y at hb
  obtain ⟨w, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback t y hy.symm
  obtain ⟨r, hr, hr'⟩ := hb.section_through (pullback.snd g (vertex S d)) w rfl
  have := isOpenImmersion_of_section _ _ hr
  obtain ⟨U, l, sq⟩ := openInClosed r (pullback.fst g (vertex S d))
  refine ⟨l ≫ U.ι ≫ j, ⟨_, U.ι ≫ j, U.ι ≫ g, l, inferInstance, Set.subset_univ _,
    rfl, inferInstance, by rw [Category.assoc, hf, Category.assoc], ?_⟩, ?_⟩
  · rw [← hr]
    exact sq.flip.paste_vert (.of_hasPullback _ _)
  · rw [← sq.w_assoc]
    simp [hr']

end Node

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil
