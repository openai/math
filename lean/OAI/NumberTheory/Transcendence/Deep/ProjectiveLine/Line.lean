module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Projective line over a base scheme. -/
abbrev ProjectiveLine (S : Scheme.{0}) : Scheme.{0} := S ⨯ PSpace (Fin 2)

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

/-- Projection of the projective line. -/
def π (S : Scheme.{0}) : ProjectiveLine S ⟶ S := prod.fst

instance : IsProper (π S) := by unfold π; infer_instance

instance : IsProjective (π S) := by
  refine ⟨Fin 2, inferInstance, prod.snd, ?_⟩
  rw [π, prod.lift_fst_snd]
  infer_instance

/-- Change of base scheme. -/
def map (f : S ⟶ T) : ProjectiveLine S ⟶ ProjectiveLine T :=
  prod.map f (𝟙 _)

lemma isPullback_map (f : S ⟶ T) :
    IsPullback (map f) (π S) (π T) f :=
  (IsPullback.of_prod_fst_with_id _ _).flip

@[reassoc (attr := simp)]
lemma map_π (f : S ⟶ T) :
    map f ≫ π T = π S ≫ f :=
  (isPullback_map f).w

@[reassoc (attr := simp)]
lemma map_snd (f : S ⟶ T) :
    map f ≫ prod.snd = prod.snd := by
  rw [map, prod.map_snd, Category.comp_id]

@[simp] lemma map_id (S : Scheme.{0}) : map (𝟙 S) = 𝟙 _ := by
  rw [map, prod.map_id_id]

lemma map_comp (f : X ⟶ S) (g : S ⟶ T) :
    map (f ≫ g) = map f ≫ map g := by
  unfold map
  rw [prod.map_map, Category.id_comp]

lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S)
    (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

instance (f : S ⟶ T) [IsIso f] : IsIso (map f) := by unfold map; infer_instance

/-! ## Charts -/

/-- The open of nonvanishing i-th coordinate. -/
def chart (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).Opens :=
  PSpace.relChart S i

lemma chart_def (S : Scheme.{0}) (i : Fin 2) :
    chart S i = (prod.snd : ProjectiveLine S ⟶ _) ⁻¹ᵁ PSpace.chart i := rfl

lemma exists_mem_chart (x : ProjectiveLine S) : ∃ i, x ∈ chart S i :=
  PSpace.exists_mem_relChart S x

lemma iSup_chart (S : Scheme.{0}) : ⨆ i, chart S i = ⊤ :=
  PSpace.iSup_relChart S

lemma chart_zero_sup_one (S : Scheme.{0}) :
    chart S 0 ⊔ chart S 1 = ⊤ := by
  apply top_le_iff.mp
  rw [← iSup_chart S]
  refine iSup_le fun i => ?_
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

lemma isAffineOpen_chart (S : Scheme.{0}) [IsAffine S] (i : Fin 2) :
    IsAffineOpen (chart S i) :=
  PSpace.isAffineOpen_relChart S i

@[simp] lemma map_preimage_chart (f : S ⟶ T) (i : Fin 2) :
    map f ⁻¹ᵁ chart T i = chart S i := by
  rw [chart_def, ← Scheme.Hom.comp_preimage, map_snd, chart_def]

/-- That a morphism lands in the i-th chart. -/
def Lands (f : X ⟶ ProjectiveLine S) (i : Fin 2) : Prop :=
  ⊤ ≤ f ⁻¹ᵁ chart S i

variable {i j : Fin 2}

lemma lands_def (f : X ⟶ ProjectiveLine S) (i : Fin 2) :
    Lands f i ↔ ⊤ ≤ f ⁻¹ᵁ chart S i := .rfl

lemma Lands.preimage_chart {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    f ⁻¹ᵁ chart S i = ⊤ :=
  top_le_iff.mp h

lemma Lands.mem {f : X ⟶ ProjectiveLine S} (h : Lands f i) (x : X) :
    f x ∈ chart S i :=
  h (show x ∈ (⊤ : X.Opens) from trivial)

lemma Lands.comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    Lands (g ≫ f) i :=
  fun x _ => h.mem (g x)

@[simp] lemma lands_map_iff (f : S ⟶ T) (g : X ⟶ ProjectiveLine S) (i : Fin 2) :
    Lands (g ≫ map f) i ↔ Lands g i := by
  rw [lands_def, Scheme.Hom.comp_preimage, map_preimage_chart, lands_def]

lemma Lands.map {g : X ⟶ ProjectiveLine S} (h : Lands g i) (f : S ⟶ T) :
    Lands (g ≫ map f) i :=
  (lands_map_iff ..).mpr h

lemma lands_chart (S : Scheme.{0}) (i : Fin 2) : Lands (chart S i).ι i :=
  (chart S i).ι_preimage_self.ge

/-! ## Coordinates -/

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

lemma eq_rev_of_ne (h : i ≠ j) : j = i.rev := by revert i j; decide

lemma rev_zero : (0 : Fin 2).rev = 1 := rfl

lemma rev_one : (1 : Fin 2).rev = 0 := rfl

/-- Coordinate section (ratio) on a chart. -/
def ratio (S : Scheme.{0}) (i : Fin 2) : Γ(ProjectiveLine S, chart S i) :=
  PSpace.relRatio S i i.rev

lemma basicOpen_ratio (S : Scheme.{0}) (hij : i ≠ j) :
    (ProjectiveLine S).basicOpen (ratio S i) = chart S i ⊓ chart S j := by
  rw [eq_rev_of_ne hij]
  exact PSpace.basicOpen_relRatio ..

/-- The coordinate of a morphism landing in a chart. -/
def Lands.coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) : Γ(X, ⊤) :=
  f.appLE _ _ h (ratio S i)

lemma coord_abs {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    h.coord = (f ≫ prod.snd).appLE (PSpace.chart i) ⊤ h (PSpace.ratio i i.rev) :=
  PSpace.appLE_relRatio ..

lemma coord_congr {f g : X ⟶ ProjectiveLine S} (e : f = g)
    (hf : Lands f i) (hg : Lands g i) : hf.coord = hg.coord := by
  subst e
  rfl

lemma coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply ..).symm

lemma coord_map {g : X ⟶ ProjectiveLine S} (h : Lands g i) (f : S ⟶ T) :
    (h.map f).coord = h.coord := by
  rw [coord_abs, coord_abs]
  apply Scheme.Hom.appLE_congr_hom_apply
  rw [Category.assoc, map_snd]

lemma coord_chart (S : Scheme.{0}) (i : Fin 2) :
    (lands_chart S i).coord = (chart S i).topIso.inv (ratio S i) := by
  rw [Lands.coord, Scheme.Opens.topIso_inv_eq_appLE]

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S)
    (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne (Ne.symm hj)]
  exact c

lemma basicOpen_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) (hij : i ≠ j) :
    X.basicOpen h.coord = f ⁻¹ᵁ chart S j := by
  erw [Lands.coord, Scheme.basicOpen_appLE, top_inf_eq, basicOpen_ratio S hij,
    Scheme.Hom.preimage_inf, h.preimage_chart, top_inf_eq]

set_option backward.isDefEq.respectTransparency false in
private lemma germ_coord_aux (f : X ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) (x : X) :
    X.presheaf.germ ⊤ x trivial (f.appLE U ⊤ h s) =
      f.stalkMap x (Y.presheaf.germ U (f x) (h trivial) s) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE, Category.assoc,
    TopCat.Presheaf.germ_res, ← Scheme.Hom.germ_stalkMap, CommRingCat.comp_apply]

lemma coord_mul_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) (k : Lands f j)
    (hij : i ≠ j) : h.coord * k.coord = 1 := by
  apply X.germOs_ext
  intro x _
  change X.presheaf.germ ⊤ x trivial _ = X.presheaf.germ ⊤ x trivial _
  erw [map_mul, map_one, coord_abs h, coord_abs k, germ_coord_aux, germ_coord_aux,
    ← map_mul]
  conv_lhs => rw [← eq_rev_of_ne hij, ← eq_rev_of_ne (Ne.symm hij)]
  erw [PSpace.germ_ratio_mul, PSpace.ratio_self, map_one, map_one]

lemma isUnit_coord_iff {f : X ⟶ ProjectiveLine S} (h : Lands f i)
    (hij : i ≠ j) : IsUnit h.coord ↔ Lands f j := by
  constructor
  · intro hu
    rw [lands_def, ← basicOpen_coord h hij, X.basicOpen_of_isUnit hu]
  · intro k
    exact IsUnit.of_mul_eq_one _ (coord_mul_coord h k hij)

/-! ## The affine line as a chart -/

/-- Inclusion of the i-th affine chart. -/
def ofAffine (S : Scheme.{0}) (i : Fin 2) : 𝔸(Unit; S) ⟶ ProjectiveLine S :=
  AffineSpace.reindex (fun _ => ()) S ≫ PSpace.ofAffine S i

private lemma isIso_reindex (S : Scheme.{0}) (i : Fin 2) :
    IsIso (AffineSpace.reindex (fun _ : {j // j ≠ i} => ()) S) := by
  refine ⟨AffineSpace.reindex (fun _ => ⟨i.rev, rev_ne i⟩) S, ?_, ?_⟩
  all_goals
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.reindex_over, AffineSpace.reindex_over, Category.id_comp]
    intro j
    rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.id_appTop_apply,
      AffineSpace.reindex_appTop_coord, AffineSpace.reindex_appTop_coord]
    try rfl
  congr 1
  exact Subtype.ext (eq_rev_of_ne (Ne.symm j.2)).symm

instance (S : Scheme.{0}) (i : Fin 2) : IsOpenImmersion (ofAffine S i) := by
  have := isIso_reindex S i
  unfold ofAffine
  infer_instance

@[simp] lemma opensRange_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (ofAffine S i).opensRange = chart S i := by
  have := isIso_reindex S i
  unfold ofAffine
  rw [Scheme.Hom.opensRange_comp_of_isIso, PSpace.opensRange_ofAffine]
  rfl

@[simp] lemma range_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    Set.range (ofAffine S i) = chart S i :=
  congrArg (fun U : (ProjectiveLine S).Opens => (U : Set (ProjectiveLine S))) (opensRange_ofAffine S i)

private lemma lands_PSpace (S : Scheme.{0}) (i : Fin 2) :
    Lands (S := S) (PSpace.ofAffine S i) i :=
  (PSpace.preimage_ofAffine S i).ge

lemma lands_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    Lands (ofAffine S i) i :=
  (lands_PSpace S i).comp _

@[reassoc (attr := simp)] lemma ofAffine_π (S : Scheme.{0}) (i : Fin 2) :
    ofAffine S i ≫ π S = 𝔸(Unit; S) ↘ S := by
  rw [ofAffine, π, Category.assoc, PSpace.ofAffine_fst, AffineSpace.reindex_over]

lemma coord_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (lands_ofAffine S i).coord = AffineSpace.coord S () := by
  have h : (lands_PSpace S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  unfold ofAffine
  rw [coord_comp (lands_PSpace S i), h, AffineSpace.reindex_appTop_coord]

@[reassoc] lemma ofAffine_map (f : S ⟶ T) (i : Fin 2) :
    ofAffine S i ≫ map f = AffineSpace.map Unit f ≫ ofAffine T i := by
  refine ((lands_ofAffine S i).map f).ext ((lands_ofAffine T i).comp _) ?_ ?_
  · rw [Category.assoc, map_π, ofAffine_π_assoc,
      Category.assoc, ofAffine_π, AffineSpace.map_over]
  · rw [coord_map (lands_ofAffine ..), coord_comp (lands_ofAffine ..),
      coord_ofAffine, coord_ofAffine, AffineSpace.map_appTop_coord]

lemma isPullback_ofAffine_map (f : S ⟶ T) (i : Fin 2) :
    IsPullback (ofAffine S i) (AffineSpace.map Unit f) (map f) (ofAffine T i) := by
  refine .of_right ?_ (ofAffine_map f i) (isPullback_map f).flip
  rw [ofAffine_π, ofAffine_π]
  exact (AffineSpace.isPullback_map f).flip

lemma preimage_ofAffine (S : Scheme.{0}) (hij : i ≠ j) :
    ofAffine S i ⁻¹ᵁ chart S j =
    𝔸(Unit; S).basicOpen (AffineSpace.coord S ()) := by
  rw [← basicOpen_coord (lands_ofAffine S i) hij, coord_ofAffine]

/-! ## Constructor -/

/-- Morphism to the projective line with a specified coordinate. -/
def mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : X ⟶ ProjectiveLine S :=
  AffineSpace.homOfVector f (fun _ => x) ≫ ofAffine S i

lemma lands_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    Lands (mk i f x) i :=
  (lands_ofAffine ..).comp _

@[reassoc (attr := simp)] lemma mk_π (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    mk i f x ≫ π S = f := by
  rw [mk, Category.assoc, ofAffine_π, AffineSpace.homOfVector_over]

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    (lands_mk i f x).coord = x := by
  unfold mk
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc] lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  refine ((lands_mk ..).comp g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, mk_π, mk_π]
  · rw [coord_comp (lands_mk ..), coord_mk, coord_mk]

@[reassoc] lemma mk_map (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) (g : S ⟶ T) :
    mk i f x ≫ map g = mk i (f ≫ g) x := by
  refine ((lands_mk ..).map g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, map_π, mk_π_assoc, mk_π]
  · rw [coord_map (lands_mk ..), coord_mk, coord_mk]

lemma preimage_mk (hij : i ≠ j) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    mk i f x ⁻¹ᵁ chart S j = X.basicOpen x := by
  rw [← basicOpen_coord (lands_mk ..) hij, coord_mk]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · simpa only [coord_mk] using coord_congr h (lands_mk ..) (lands_mk ..)
  · rintro ⟨rfl, rfl⟩
    rfl

lemma mk_eq_iff (hij : i ≠ j) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk j g y ↔ f = g ∧ x * y = 1 := by
  have hi := lands_mk i f x
  have hj := lands_mk j g y
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · have hj' : Lands (mk i f x) j := h.symm ▸ hj
      have h' := coord_mul_coord hi hj' hij
      rwa [coord_congr h hj' hj, coord_mk, coord_mk] at h'
  · rintro ⟨h, e⟩
    have hu : IsUnit x := IsUnit.of_mul_eq_one _ e
    have hj' : Lands (mk i f x) j := by
      rwa [← isUnit_coord_iff hi hij, coord_mk]
    refine hj'.ext hj ?_ ?_
    · rw [mk_π, mk_π, h]
    · have h' := coord_mul_coord hi hj' hij
      rw [coord_mk] at h'
      rw [coord_mk]
      exact hu.mul_left_cancel (h'.trans e.symm)

lemma comp_ofAffine (i : Fin 2) (f : X ⟶ 𝔸(Unit; S)) :
    f ≫ ofAffine S i =
    mk i (f ≫ 𝔸(Unit; S) ↘ S) (f.appTop (AffineSpace.coord S ())) := by
  refine ((lands_ofAffine ..).comp f).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, ofAffine_π, mk_π]
  · rw [coord_comp (lands_ofAffine ..), coord_ofAffine, coord_mk]

instance (i : Fin 2) (f : X ⟶ S) [IsClosedImmersion f] (x : Γ(X, ⊤)) :
    IsClosedImmersion (mk i f x) := by
  have : IsClosedImmersion (mk i f x ≫ π S) := by rw [mk_π]; infer_instance
  exact IsClosedImmersion.of_comp _ (π S)

/-! ## Points -/

variable {A B : Type} [CommRing A] [CommRing B]

/-- Point with specified coordinate. -/
def mkPt (i : Fin 2) (s : S.pt A) (x : A) : (ProjectiveLine S).pt A :=
  ⟨mk i s.hom (Sp.global x)⟩

@[simp] lemma hom_mkPt (i : Fin 2) (s : S.pt A) (x : A) :
    (mkPt i s x).hom = mk i s.hom (Sp.global x) := rfl

@[simp] lemma π_pt_mkPt (i : Fin 2) (s : S.pt A) (x : A) :
    (π S).pt (mkPt i s x) = s :=
  Scheme.pt.ext (mk_π ..)

@[simp] lemma mkPt_map (i : Fin 2) (s : S.pt A) (x : A) (f : A →+* B) :
    (mkPt i s x).map f = mkPt i (s.map f) (f x) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_map, hom_mkPt, comp_mk, Sp.appTop_map_global, hom_mkPt, Scheme.pt.hom_map]

@[simp] lemma map_pt_mkPt (i : Fin 2) (s : S.pt A) (x : A) (f : S ⟶ T) :
    (map f).pt (mkPt i s x) = mkPt i (f.pt s) x :=
  Scheme.pt.ext (mk_map ..)

lemma mk_pt (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) (p : X.pt A) :
    (mk i f x).pt p = mkPt i (f.pt p) (p.evalΓ x) := by
  apply Scheme.pt.ext
  rw [hom_mkPt, Scheme.pt.global_evalΓ]
  exact comp_mk ..

lemma ofAffine_pt (i : Fin 2) (p : 𝔸(Unit; S).pt A) :
    (ofAffine S i).pt p =
      mkPt i ((𝔸(Unit; S) ↘ S).pt p) (p.evalΓ (AffineSpace.coord S ())) := by
  apply Scheme.pt.ext
  rw [hom_mkPt, Scheme.pt.global_evalΓ]
  exact comp_ofAffine ..

@[simp] lemma mkPt_inj (i : Fin 2) (s t : S.pt A) (x y : A) :
    mkPt i s x = mkPt i t y ↔ s = t ∧ x = y := by
  rw [Scheme.pt.ext_iff, hom_mkPt, hom_mkPt, mk_inj, ← Scheme.pt.ext_iff,
    Sp.global.injective.eq_iff]

lemma mkPt_eq_iff (hij : i ≠ j) (s t : S.pt A) (x y : A) :
    mkPt i s x = mkPt j t y ↔ s = t ∧ x * y = 1 := by
  rw [Scheme.pt.ext_iff, hom_mkPt, hom_mkPt, mk_eq_iff hij, ← Scheme.pt.ext_iff,
    ← map_mul, ← map_one Sp.global, Sp.global.injective.eq_iff]

lemma lands_iff_exists_mkPt (p : (ProjectiveLine S).pt A) (i : Fin 2) :
    Lands p.hom i ↔ ∃ x, p = mkPt i ((π S).pt p) x := by
  constructor
  · intro h
    refine ⟨Sp.global.symm h.coord, Scheme.pt.ext ?_⟩
    rw [hom_mkPt, RingEquiv.apply_symm_apply]
    exact h.mk_coord.symm
  · rintro ⟨x, h⟩
    rw [h]
    exact lands_mk ..

section
variable [IsLocalRing A]

lemma lands_iff_support (p : (ProjectiveLine S).pt A) (i : Fin 2) :
    Lands p.hom i ↔ p.support ∈ chart S i :=
  ⟨fun h => h.mem _, fun h x _ =>
    (p.specializes_support x).mem_open (chart S i).isOpen h⟩

lemma support_mem_chart_iff (p : (ProjectiveLine S).pt A) (i : Fin 2) :
    p.support ∈ chart S i ↔ ∃ x, p = mkPt i ((π S).pt p) x := by
  rw [← lands_iff_support, lands_iff_exists_mkPt]

lemma exists_mkPt (p : (ProjectiveLine S).pt A) :
    ∃ i s x, p = mkPt i s x := by
  obtain ⟨i, hi⟩ := exists_mem_chart p.support
  exact ⟨i, _, (support_mem_chart_iff ..).mp hi⟩

@[simp] lemma support_mkPt (i : Fin 2) (s : S.pt A) (x : A) :
    (mkPt i s x).support ∈ chart S i :=
  (lands_iff_support ..).mp (lands_mk ..)

lemma support_mkPt_iff (hij : i ≠ j) (s : S.pt A) (x : A) :
    (mkPt i s x).support ∈ chart S j ↔ IsUnit x := by
  rw [support_mem_chart_iff, π_pt_mkPt]
  simp only [mkPt_eq_iff hij, true_and]
  exact (isUnit_iff_exists_inv).symm

end

/-! ## Zero and infinity -/

/-- Center of a chart. -/
def center (S : Scheme.{0}) (i : Fin 2) : S ⟶ ProjectiveLine S :=
  mk i (𝟙 S) 0

instance (S : Scheme.{0}) (i : Fin 2) : IsClosedImmersion (center S i) := by
  unfold center
  infer_instance

@[reassoc (attr := simp)] lemma center_π (S : Scheme.{0}) (i : Fin 2) :
    center S i ≫ π S = 𝟙 S :=
  mk_π ..

lemma lands_center (S : Scheme.{0}) (i : Fin 2) : Lands (center S i) i :=
  lands_mk ..

lemma coord_center (S : Scheme.{0}) (i : Fin 2) : (lands_center S i).coord = 0 :=
  coord_mk ..

lemma comp_center (i : Fin 2) (f : X ⟶ S) :
    f ≫ center S i = mk i f 0 := by
  rw [center, comp_mk, Category.comp_id, map_zero]

@[simp] lemma center_pt (i : Fin 2) (s : S.pt A) :
    (center S i).pt s = mkPt i s 0 := by
  rw [center, mk_pt, map_zero, Scheme.pt.pt_id]

@[reassoc] lemma center_map (i : Fin 2) (f : S ⟶ T) :
    center S i ≫ map f = f ≫ center T i := by
  rw [comp_center, center, mk_map, Category.id_comp]

lemma isPullback_center_map (i : Fin 2) (f : S ⟶ T) :
    IsPullback (center S i) f (map f) (center T i) := by
  refine .of_right ?_ (center_map ..) (isPullback_map f).flip
  rw [center_π, center_π]
  exact .of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

lemma preimage_center (S : Scheme.{0}) (hij : i ≠ j) :
    center S i ⁻¹ᵁ chart S j = ⊥ := by
  rw [center, preimage_mk hij, Scheme.basicOpen_zero]

lemma eq_center_pt_of_notMem {K : Type} [Field K]
    (p : (ProjectiveLine S).pt K) (hij : i ≠ j) (hp : p.support ∉ chart S j) :
    p = (center S i).pt ((π S).pt p) := by
  obtain ⟨k, s, x, rfl⟩ := exists_mkPt p
  have hkj : k ≠ j := by rintro rfl; exact hp (support_mkPt ..)
  have hki : k = i :=
    (eq_rev_of_ne (Ne.symm hkj)).trans (eq_rev_of_ne (Ne.symm hij)).symm
  rw [support_mkPt_iff hkj, isUnit_iff_ne_zero, not_not] at hp
  rw [π_pt_mkPt, center_pt, hp, hki]

lemma range_center (S : Scheme.{0}) (hij : i ≠ j) :
    Set.range (center S i) = (chart S j : Set (ProjectiveLine S))ᶜ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩ h
    change s ∈ center S i ⁻¹ᵁ chart S j at h
    rw [preimage_center S hij] at h
    exact h
  · intro x hx
    let p : (ProjectiveLine S).pt ((ProjectiveLine S).residueField x) :=
      ⟨(ProjectiveLine S).fromSpecResidueField x⟩
    have hp : p.support = x := Scheme.fromSpecResidueField_apply ..
    have h := eq_center_pt_of_notMem p hij (hp.symm ▸ hx)
    rw [← hp, h, Scheme.pt.support_pt]
    exact Set.mem_range_self _

/-- Zero section (center of chart zero). -/
abbrev zero (S : Scheme.{0}) : S ⟶ ProjectiveLine S := center S 0

/-- Infinity section (center of chart one). -/
abbrev infty (S : Scheme.{0}) : S ⟶ ProjectiveLine S := center S 1

lemma range_zero (S : Scheme.{0}) :
    Set.range (zero S) = (chart S 1 : Set (ProjectiveLine S))ᶜ :=
  range_center S zero_ne_one

lemma range_infty (S : Scheme.{0}) :
    Set.range (infty S) = (chart S 0 : Set (ProjectiveLine S))ᶜ :=
  range_center S one_ne_zero

end ProjectiveLine

/-! ## Spec of a polynomial ring -/

namespace Sp

variable {R A : Type} [CommRing R] [CommRing A] {X : Scheme.{0}}

/-- Morphism to Spec R[X] with a specified coordinate. -/
def homPoly (f : X ⟶ Sp R) (x : Γ(X, ⊤)) : X ⟶ Sp (Polynomial R) :=
  adj.symm (Polynomial.eval₂RingHom (adj f) x)

@[reassoc (attr := simp)]
lemma homPoly_C (f : X ⟶ Sp R) (x : Γ(X, ⊤)) :
    homPoly f x ≫ map Polynomial.C = f := by
  apply adj.injective
  ext a
  rw [adj_comp_map, homPoly, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_C ..

@[simp] lemma homPoly_appTop_X (f : X ⟶ Sp R) (x : Γ(X, ⊤)) :
    (homPoly f x).appTop (global Polynomial.X) = x := by
  rw [homPoly, adj_symm_appTop]
  exact Polynomial.eval₂_X ..

lemma hom_poly_ext {f g : X ⟶ Sp (Polynomial R)}
    (h : f ≫ map Polynomial.C = g ≫ map Polynomial.C)
    (h' : f.appTop (global Polynomial.X) = g.appTop (global Polynomial.X)) :
    f = g := by
  apply adj.injective
  refine Polynomial.ringHom_ext (fun a => ?_) h'
  rw [← adj_comp_map, ← adj_comp_map, h]

@[reassoc] lemma map_poly_C (f : R →+* A) :
    map (Polynomial.mapRingHom f) ≫ map Polynomial.C =
    map Polynomial.C ≫ map f := by
  rw [← map_comp, ← map_comp]
  congr 1
  ext a : 1
  exact Polynomial.map_C ..

/-- Canonical isomorphism from Spec polynomial ring to affine line. -/
def polyToAffine (R : Type) [CommRing R] : Sp (Polynomial R) ⟶ 𝔸(Unit; Sp R) :=
  AffineSpace.homOfVector (map Polynomial.C) (fun _ => global Polynomial.X)

@[reassoc (attr := simp)]
lemma polyToAffine_over (R : Type) [CommRing R] :
    polyToAffine R ≫ 𝔸(Unit; Sp R) ↘ Sp R = map Polynomial.C :=
  AffineSpace.homOfVector_over ..

@[simp] lemma polyToAffine_appTop_coord (R : Type) [CommRing R] (i : Unit) :
    (polyToAffine R).appTop (AffineSpace.coord (Sp R) i) = global Polynomial.X :=
  AffineSpace.homOfVector_appTop_coord ..

instance : IsIso (polyToAffine R) := by
  refine ⟨homPoly (𝔸(Unit; Sp R) ↘ Sp R) (AffineSpace.coord (Sp R) ()), ?_, ?_⟩
  · apply hom_poly_ext
    · rw [Category.assoc, homPoly_C, polyToAffine_over, Category.id_comp]
    · rw [Scheme.Hom.comp_appTop_apply, homPoly_appTop_X, polyToAffine_appTop_coord,
        Scheme.Hom.id_appTop_apply]
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, polyToAffine_over, homPoly_C, Category.id_comp]
    · rintro ⟨⟩
      rw [Scheme.Hom.comp_appTop_apply, polyToAffine_appTop_coord,
        homPoly_appTop_X, Scheme.Hom.id_appTop_apply]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] lemma map_polyToAffine (f : R →+* A) :
    map (Polynomial.mapRingHom f) ≫ polyToAffine R =
    polyToAffine A ≫ AffineSpace.map Unit (map f) := by
  apply AffineSpace.hom_ext
  · simp [map_poly_C]
  intro i
  simp

end Sp

namespace ProjectiveLine

variable {X : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]

section
variable (R) (i : Fin 2)

/-- Affine chart as Spec R[X]. -/
def ofPoly : Sp (Polynomial R) ⟶ ProjectiveLine (Sp R) :=
  Sp.polyToAffine R ≫ ofAffine (Sp R) i

instance : IsOpenImmersion (ofPoly R i) := by unfold ofPoly; infer_instance

@[simp] lemma opensRange_ofPoly :
    (ofPoly R i).opensRange = chart (Sp R) i := by
  unfold ofPoly
  rw [Scheme.Hom.opensRange_comp_of_isIso, opensRange_ofAffine]

@[simp] lemma range_ofPoly : Set.range (ofPoly R i) = chart (Sp R) i := by
  rw [← opensRange_ofPoly]
  rfl

lemma lands_ofPoly : Lands (ofPoly R i) i :=
  (lands_ofAffine ..).comp _

@[reassoc (attr := simp)] lemma ofPoly_π :
    ofPoly R i ≫ π (Sp R) = Sp.map Polynomial.C := by
  rw [ofPoly, Category.assoc, ofAffine_π, Sp.polyToAffine_over]

lemma coord_ofPoly :
    (lands_ofPoly R i).coord = Sp.global Polynomial.X := by
  unfold ofPoly
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, Sp.polyToAffine_appTop_coord]

lemma ofPoly_eq_mk :
    ofPoly R i = mk i (Sp.map Polynomial.C) (Sp.global Polynomial.X) := by
  simpa only [ofPoly_π, coord_ofPoly] using (lands_ofPoly R i).mk_coord.symm

end

lemma preimage_ofPoly (R : Type) [CommRing R] {i j : Fin 2} (hij : i ≠ j) :
    ofPoly R i ⁻¹ᵁ chart (Sp R) j =
    (Sp (Polynomial R)).basicOpen (Sp.global Polynomial.X) := by
  rw [ofPoly_eq_mk, preimage_mk hij]

lemma comp_ofPoly (i : Fin 2) (f : X ⟶ Sp (Polynomial R)) :
    f ≫ ofPoly R i = mk i (f ≫ Sp.map Polynomial.C)
      (f.appTop (Sp.global Polynomial.X)) := by
  rw [ofPoly_eq_mk, comp_mk]

lemma map_comp_ofPoly (i : Fin 2) (f : Polynomial R →+* A) :
    Sp.map f ≫ ofPoly R i =
    mk i (Sp.map (f.comp Polynomial.C)) (Sp.global (f Polynomial.X)) := by
  rw [comp_ofPoly, Sp.map_comp, Sp.appTop_map_global]

@[reassoc] lemma homPoly_ofPoly (i : Fin 2) (f : X ⟶ Sp R) (x : Γ(X, ⊤)) :
    Sp.homPoly f x ≫ ofPoly R i = mk i f x := by
  rw [comp_ofPoly, Sp.homPoly_C, Sp.homPoly_appTop_X]

@[reassoc] lemma ofPoly_map (i : Fin 2) (f : R →+* A) :
    ofPoly A i ≫ map (Sp.map f) =
    Sp.map (Polynomial.mapRingHom f) ≫ ofPoly R i := by
  rw [ofPoly, ofPoly, Category.assoc, ofAffine_map, Sp.map_polyToAffine_assoc]

lemma ofPoly_pt (i : Fin 2) (p : (Sp (Polynomial R)).pt A) :
    (ofPoly R i).pt p =
    mkPt i ((Sp.map Polynomial.C).pt p) (p.toRingHom Polynomial.X) := by
  rw [ofPoly_eq_mk, mk_pt, Scheme.pt.evalΓ_global]

lemma isPullback_ofPoly_map (i : Fin 2) (f : R →+* A) :
    IsPullback (ofPoly A i) (Sp.map (Polynomial.mapRingHom f))
      (map (Sp.map f)) (ofPoly R i) := by
  unfold ofPoly
  refine .paste_horiz ?_ (isPullback_ofAffine_map ..)
  exact .of_horiz_isIso ⟨(Sp.map_polyToAffine f).symm⟩

end ProjectiveLine

end AlgebraicGeometry
