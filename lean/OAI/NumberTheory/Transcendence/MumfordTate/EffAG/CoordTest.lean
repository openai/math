module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GoalOf
import OAI.NumberTheory.Transcendence.Eff.Quot
import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Coordinate and strict normal crossings tests

Assuming the ring-level tests (`GeomTest.Formal`). To certify coordinates,
we search over affine opens of source and target and use `Geo.Smooth`'s
criteria on rings. Affine opens and their rings are accessible using the
earlier API. Smoothness, étaleness and relative dimension can themselves
be tested by coordinates. And strict normal crossings by certificates
trivializing them on affine opens. We also include computing products
of ideals via affine opens.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.GeomTest


/-! ## Presenting maps on affine open rings -/

def hasView {A B : CommRingCat.{0}} [ERep A] [ERep B] (f : A ⟶ B) : ETask :=
  FIND _v : RingView f.hom, True

private def isoView {A B : CommRingCat.{0}} (f : A ⟶ B) [IsIso f] : RingView f.hom where
  n := 0
  eqns := ⟨[]⟩
  gen := Fin.elim0
  solves := AP.space_solves (m := 0) _ _
  lift_exists ρ _ _ :=
    ⟨ρ.comp (inv f).hom, RingHom.ext fun x => congrArg ρ (ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x),
      funext fun i => Fin.elim0 i⟩
  ext h _ := RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso f).surjective x
    exact DFunLike.congr_fun h y

local macro "CR " A:ident ", " t:term : term =>
  `(ALL ($A:ident : CommRingCat.{0}) [ERep $A] [IsNoetherianRing $A],
    enumRing $A ⟶ₑ $t)

@[local effect low] private lemma hasView_iso :
    Can (CR A, CR B, ALL (f : A ⟶ B) [IsIso f], hasView f) := by
  eff_intro' A B f @_
  eff_use isoView f
  · eff_rep
    eff_change getE (AP.mk 0 (⟨[]⟩ : Eqns A (Fin 0))) ∧ₑ
      getE (Fin.elim0 : Fin 0 → B)
    eff
  · trivial

@[local effect] private lemma hasView_comp [ViewAPI] :
    Can (CR A, CR B, CR C, INPUT (f : A ⟶ B) (g : B ⟶ C),
      hasView f ⟶ₑ hasView g ⟶ₑ hasView (f ≫ g)) := by
  eff_intro' A B C f g +hf +hg
  eff_obtain v _ := hf
  eff_obtain w _ := hg
  eff_apply ViewAPI.compose A B f.hom v C g.hom w <;> eff

@[local effect] private lemma hasView_appTop [AffineAPI] :
    Can (ERING R, ESCH R X Y, ALL [IsAffine X.X] [IsAffine Y.X],
      INPUT f : X ⟶ Y, hasView f.hom.appTop) := AffineAPI.viewMap

section
variable [SubAPI] [RegAPI] [FullMapAPI] [ViewAPI] [AffineAPI]

attribute [local instance] IsLocallyNoetherian.component_noetherian

@[local effect] lemma hasView_appLE :
    Can (ERING R, ESCH R X Y,
      INPUT (f : X ⟶ Y) (U : Y.X.affineOpens) (V : X.X.affineOpens),
      ALL h, hasView (f.hom.appLE U V h)) := by
  eff_intro' R X Y f U V h
  have : IsAffine (X.openSub V).X := V.property
  have : IsAffine (Y.openSub U).X := U.property
  have e : f.hom.appLE U V h =
      (topIso Y U).inv ≫ (f.openSub V U h).hom.appTop ≫ (topIso X V).hom := by
    rw [Iso.eq_inv_comp]
    rw [SFT.Hom.openSub_hom]
    exact Arrow.w (arrowResLEAppIso f.hom U V h).hom
  rw [e]
  eff

end

/-! ## Search for a cover -/

section
variable {R : Type} [CommRing R] (X : SchFT R)

def AffCover (U : X.X.Opens) (p : X.X.affineOpens → Prop) : Prop :=
  ∀ x ∈ U, ∃ V : X.X.affineOpens, x ∈ V.val ∧ p V

open TopologicalSpace in
private lemma cov_iff [IsNoetherianRing R] (U : X.X.Opens) (p) :
    AffCover X U p ↔ ∃ (n : ℕ) (v : Fin n → X.X.affineOpens),
      (∀ i, p (v i)) ∧ U ≤ ⨆ i, (v i).val := by
  constructor
  · intro h
    have hc : IsCompact (U : Set X.X) := NoetherianSpace.isCompact _
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover
      (fun i : Subtype p => i.val.val) (fun i => i.val.val.isOpen) (by
        intro x hx; obtain ⟨V, g, hV⟩ := h x hx
        exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, g⟩)
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥t
    refine ⟨n, fun i => e.symm i, fun i => (e.symm i).val.property, fun x hx => ?_⟩
    obtain ⟨i, hi, g⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Opens.mem_iSup.mpr ⟨e ⟨i, hi⟩, by simpa⟩
  · rintro ⟨n, v, p, h⟩ x hx
    obtain ⟨i, g⟩ := Opens.mem_iSup.mp (h hx)
    exact ⟨_, g, p i⟩

end

@[local effect] lemma semi_cov [SubAPI] [AffineAPI] :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
      ALL p, (INPUT V, semi (p V)) ⟶ₑ semi (AffCover X U p)) := by
  simp only [cov_iff]
  eff

/-! ## Coordinate tests -/

private def formalOK {A B ι : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (z : ι → B) : Bool → Prop
  | false => f.FormalCoord z
  | true => f.FormalChart z

private def ok {X Y : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (x : X)
    (z : ι → X.Os x) : Bool → Prop
  | false => f.Coord x z
  | true => f.Chart x z

private def okOn {X Y : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (U : X.Opens)
    (z : ι → Γ(X, U)) (b : Bool) : Prop :=
  ∀ x (hx : x ∈ U), ok f x (fun i => X.germOs U x hx (z i)) b

section
variable {R ι : Type} [CommRing R] [IsNoetherianRing R] [Finite ι]
    {X Y : SchFT R} (f : X ⟶ Y)

private lemma ok_iff (W : X.X.Opens) (z : ι → Γ(X.X, W)) (b) :
    okOn f.hom W z b ↔ AffCover X W (fun V =>
      ∃ (h : V.val ≤ W) (U : Y.X.affineOpens) (e : V.val ≤ f.hom ⁻¹ᵁ U.val),
        formalOK (f.hom.appLE U V e).hom
          (fun i => X.X.presheaf.map (homOfLE h).op (z i)) b) := by
  have main (V : X.X.affineOpens) (h : V.val ≤ W) (U : Y.X.affineOpens) e :
      formalOK (f.hom.appLE U V e).hom (fun i => X.X.presheaf.map (homOfLE h).op (z i)) b ↔
      ∀ x (hx : x ∈ V.val), ok f.hom x (fun i => X.X.germOs W x (h hx) (z i)) b := by
    refine (and_iff_right (f.hom.finitePresentation_appLE U.property V.property e)).symm.trans ?_
    cases b
    · rw [formalOK, ← f.hom.forall_coord_iff_affine U.property V.property]
      simp only [Scheme.germOs_res, ok]
    · rw [formalOK, ← f.hom.forall_chart_iff_affine U.property V.property]
      simp only [Scheme.germOs_res, ok]
  simp only [main, AffCover]
  constructor
  · intro hz x hx
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show f.hom x ∈ (⊤ : Y.X.Opens) from trivial)
    obtain ⟨V, hV, hxV, h⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ f.hom ⁻¹ᵁ U from ⟨hx, hxU⟩)
    exact ⟨⟨V, hV⟩, hxV, fun _ hy => (h hy).1, ⟨U, hU⟩, fun _ hy => (h hy).2, fun _ _ => hz _ _⟩
  · intro h x hx
    obtain ⟨_, hx', _, _, _, t⟩ := h x hx
    exact t x hx'

end

attribute [local instance] IsLocallyNoetherian.component_noetherian
class Formal : Prop where
  task : GoalOf @GeomAPI.formal

@[local effect] private lemma semi_formalOK [Formal] :
    Can (CR A, CR B, INPUT u : A ⟶ B, hasView u ⟶ₑ
      EFIN ι, INPUT (z : ι → B) (b : Bool), semi (formalOK u.hom z b)) := by
  eff_intro' A B u +hu ι z b
  eff_obtain v _ := hu
  eff_have := Formal.task A B u.hom v eff_snd eff_snd ι z
  all_goals try eff
  eff_cases e : b = false
  · eff
  · rw [e, formalOK]
    eff
  · rw [Bool.eq_true_of_not_eq_false e, formalOK]
    eff

section
variable [SubAPI] [RegAPI] [FullMapAPI] [ViewAPI] [AffineAPI] [Formal]

@[local effect] private lemma semi_ok :
    Can (ERING R, ESCH R X Y,
      INPUT (f : X ⟶ Y) (W : X.X.Opens),
      EFIN ι, INPUT (z : ι → Γ(X.X, W)) (b : Bool), semi (okOn f.hom W z b)) := by
  simp only [ok_iff]
  eff [hasView_appLE]

lemma coordTests :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
      EFIN ι, INPUT (U : X.X.Opens) (z : ι → Γ(X.X, U)),
        semi (CoordOn f.hom U z) ∧ₑ semi (ChartOn f.hom U z)) := by
  eff_intro' R X Y f ι U z
  eff_change semi (okOn f.hom U z false) ∧ₑ semi (okOn f.hom U z true)
  eff

end

/-! ## Smooth, étale, relative dimension -/

open Scheme.Hom
attribute [local effect] coordTests

private lemma dim_iff {R : Type} [CommRing R]
    {X Y : SchFT R} (f : X ⟶ Y) (n : ℕ) :
    SmoothDim f.hom n ↔ AffCover X ⊤ (fun V =>
      ∃ z : Fin n → Γ(X.X, V.val), ChartOn f.hom V.val z) := by
  rw [SmoothDim, smooth_iff_forall_smoothAt, ← forall_and]
  refine forall_congr' fun x => ?_
  rw [imp_iff_right (by trivial : x ∈ (⊤ : X.X.Opens))]
  constructor
  · rintro ⟨hx, rfl⟩
    obtain ⟨_, h⟩ := hx.exists_chart
    obtain ⟨_, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (show f.hom x ∈ (⊤ : Y.X.Opens) from trivial)
    obtain ⟨V, hxV, e, t, -, hV, -, ht⟩ :=
      h.exists_affine hU hxU (show x ∈ (⊤ : X.X.Opens) from trivial)
    exact ⟨⟨V, hV⟩, hxV, t, (f.hom.forall_chart_iff_affine hU hV e t).mpr ht⟩
  · rintro ⟨_, hxV, _, h⟩
    exact ⟨(h _ hxV).smoothAt, by rw [(h _ hxV).rdim, Nat.card_fin]⟩

lemma smoothTests [SubAPI] [RegAPI] [FullMapAPI] [ViewAPI] [AffineAPI] [Formal] :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
      semi (Smooth f.hom) ∧ₑ semi (Etale f.hom) ∧ₑ
      (INPUT n : ℕ, semi (SmoothDim f.hom n))) := by
  eff_intro' R X Y f
  have h₁ : CoordOn f.hom ⊤ (fun _ : Fin 0 => 0) ↔ Smooth f.hom := by
    simp [CoordOn, coord_empty, smooth_iff_forall_smoothAt]
  have h₂ : ChartOn f.hom ⊤ (fun _ : Fin 0 => 0) ↔ Etale f.hom := by
    simp [ChartOn, chart_empty, etale_iff_forall_etaleAt]
  rw [← h₁, ← h₂]
  simp only [dim_iff]
  eff

/-! ## Strict normal crossings -/

private lemma snc_cov {R ι : Type} [CommRing R] [IsNoetherianRing R]
    {X Y : SchFT R} (f : X ⟶ Y) [Finite ι] (D : ι → X.X.IdealSheafData) :
    f.hom.SNC D ↔ AffCover X ⊤ (fun V =>
      ∃ (U : Y.X.affineOpens) (e : V.val ≤ f.hom ⁻¹ᵁ U.val)
        (p : ι → Prop) (z : Subtype p → Γ(X.X, V.val)),
        formalOK (f.hom.appLE U V e).hom z false ∧
        (∀ i, (D i.val).ideal V = Ideal.span {z i}) ∧
        (∀ i, p i ∨ (D i).ideal V = ⊤)) := by
  rw [snc_iff]
  constructor
  · intro h x hx
    obtain ⟨U, hU, hu, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show f.hom x ∈ (⊤ : Y.X.Opens) from trivial)
    obtain ⟨V, e, z, hV, -, -, hz, h1, h2⟩ := (h x).exists_affine hU hu hx
    exact ⟨V, hV, ⟨U, hU⟩, e, _, z, hz, h1, fun i => or_iff_not_imp_left.mpr (h2 i)⟩
  · intro h x
    obtain ⟨V, hx, U, e, p, z, hz, h1, h2⟩ := h x trivial
    have hp (i : active x D) : p i := (h2 i).resolve_right fun eq =>
      ((D i).mem_support_iff_stalk_ne_top.mp i.property)
        (by rw [← (D i).map_germOs_ideal V x hx, eq, Ideal.map_top])
    exact .of_affine U.property V hx e
      (f.hom.finitePresentation_appLE U.property V.property e) (z := z) hz
      (a := fun i => ⟨i, hp i⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun i : Subtype p => i.val) h))
      (fun i => h1 ⟨i, hp i⟩)

lemma sncTest [SubAPI] [RegAPI] [FullMapAPI] [ViewAPI] [AffineAPI] [Formal] :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
      EFIN ι, INPUT D : ι → X.X.IdealSheafData, semi (f.hom.SNC D)) := by
  simp only [snc_cov]
  eff [hasView_appLE]

/-! ## Product of ideals -/

lemma idealOps [SubAPI] [RegAPI] [AffineAPI] : GoalOf @GeomAPI.idealOps := by
  eff_intro' R X
  eff_split
  · eff_split
    · eff_change idealData X ⊤
      eff
    eff_intro I J
    eff_search_eq fun K => AffCover X ⊤ (fun V =>
      K.ideal V = I.ideal V * J.ideal V)
    · intro K
      constructor
      · intro h
        refine Scheme.IdealSheafData.ext_stalk (fun x => ?_)
        obtain ⟨V, hx, e⟩ := h x trivial
        rw [← K.map_germOs_ideal V x hx, ← (I*J).map_germOs_ideal V x hx,
          e, I.ideal_mul, Pi.mul_apply]
      · rintro rfl x hx
        obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset hx
        exact ⟨⟨V, hV⟩, hx, by dsimp only; rw [I.ideal_mul, Pi.mul_apply]⟩
    · eff
    · eff
  · eff_split
    · eff_change idealData X ⊥
      eff
    · eff_intro I J
      rw [Scheme.IdealSheafData.add_eq_sup]
      eff

end OAI.NumberTheory.Transcendence.Effective.GeomTest
