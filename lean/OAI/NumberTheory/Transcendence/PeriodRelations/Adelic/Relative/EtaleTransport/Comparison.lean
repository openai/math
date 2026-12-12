module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Supports
public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Deep.Artin.EB
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular

/-!
# Reflecting comparison

A two-way implication: when we know that the *topological* stalk
of direct image is computed on the fiber, Archimedean comparison
for relative cohomology at a point is equivalent to étale base
change there.

In particular this gives us comparison above generic supports,
using étale strict local base change. `Sound` refers to the
base change map being a quasi-isomorphism at a specified stalk,
for constant ℤ/m coefficients.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Topology Arch

/-- Computing stalk of derived direct image on a topological fiber. -/
def Fibered (m : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Geom (TopSite X) (TopSite Y)) (y : Y) : Prop :=
  ∀ {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [Subsingleton Y']
    {j : Geom (TopSite X') (TopSite X)}
    {g : Geom (TopSite X') (TopSite Y')}
    {i : Geom (TopSite Y') (TopSite Y)}
    (sq : TopCart j g f i) (p : Y'), i p = y → Sound m sq.geom_comm p

lemma restrict_comp_id {S : Site} {T : Site}
    {j : Geom S T} {i : Geom T S} (e : i.comp j = .id _) (m : ℕ) :
    (restrict m j).rg.comp (restrict m i).rg = .id _ := by
  rw [← CxSh.Arrow.rg_comp]
  change (restrict m (i.comp j)).rg = _
  rw [e]
  exact CxSh.Arrow.rg_id

lemma restrict_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Geom (TopSite X) (TopSite Y)) (hf : IsHomeomorph f) (m : ℕ) :
    (restrict m f).rg.Qiso := by
  let g := TopSite.map (⟨_,hf.homeomorph.symm.continuous⟩ : C(Y,X))
  have a : f.comp g = .id _ := TopSite.geom_ext hf.homeomorph.apply_symm_apply
  have b : g.comp f = .id _ := TopSite.geom_ext hf.homeomorph.symm_apply_apply
  exact Cx.Hom.qiso_of_bijective _ (fun i =>
    Function.bijective_iff_has_inverse.mpr ⟨(restrict m g).rg.f i,
      fun x => Cx.Hom.congr_f (restrict_comp_id a m) x,
      fun x => Cx.Hom.congr_f (restrict_comp_id b m) x⟩)

lemma fibered_subsingleton (m : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Geom (TopSite X) (TopSite Y)) (y : Y) [Subsingleton Y] :
    Fibered m f y := by
  intro X' Y' _ _ _ j g i sq p _
  refine (CxSh.Arrow.qiso_Rpush_app_iff _ sq.geom_comm
    (TopSite.isCenter_subsingleton p) (TopSite.isCenter_subsingleton _)).mpr ?_
  have hi : IsHomeomorph (i : Y' → Y) := by
    let e : Y' ≃ₜ Y := {
      toFun := i, invFun := fun _ => p
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := i.continuous
      continuous_invFun := continuous_const }
    exact e.isHomeomorph
  exact restrict_homeo j (sq.isHomeomorph_f hi) m

lemma id_subsingleton {S : Scheme.{0}} (s : S.pt ℂ) :
    Subsingleton (Scheme.Hom.An (𝟙 S) s) :=
  ⟨fun _ _ => Subtype.ext ((idAn_val ..).trans (idAn_val ..).symm)⟩

variable {X Y Z S : Scheme.{0}} {L : Type} [Field L]
variable [EtaleAnFacts] [ArtinComparison] {m : ℕ} [NeZero m]

lemma sound_field (π : X ⟶ Sp L)
    [IsSFT π]
    [IsAlgClosed L] (t : (Sp L).pt ℂ) :
    Sound m (relComm π (Category.comp_id π) t) (idAn t) := by
  refine (CxSh.Arrow.qiso_Rpush_app_iff _ (relComm π (Category.comp_id π) t)
    (idAn_center t _) (isStrictCenter_field _).etCenter).mpr ?_
  have h := ArtinComparison.qiso (SFT.mk X π) t m
  rw [relCompare_eq] at h
  exact h

variable {π : X ⟶ S} {π' : Y ⟶ S} {f : X ⟶ Y} {s : S.pt ℂ}

/-- Compare at a point by comparing over any algebraically closed
field through which the point factors. -/
lemma reflect (w : f ≫ π' = π) [IsSFT f]
    (y : π'.An s) (fiber : Fibered m (relMap f w s) y)
    [IsAlgClosed L] {i : Sp L ⟶ Y} (t : (Sp L).pt ℂ) (he : i.pt t = y.val)
    {j : Z ⟶ X} {g : Z ⟶ Sp L} (sq : IsPullback j g f i) :
    Sound m (relComm f w s) y ↔ Sound m (EtSite.cart sq) (toGeomPt t) := by
  have := id_subsingleton t
  have image (z : g.An t) : f.pt (j.pt z.val) = y.val := by
    rw [← Scheme.pt.pt_comp, sq.w, Scheme.pt.pt_comp,z.property,he]
  have val (x) : i.pt (inc (𝟙 _) t x) = y.val :=
    (congrArg i.pt (idAn_val t x)).trans he
  let u : C(g.An t, π.An s) := {
    toFun z := ⟨j.pt z.val, by
      rw [← w,Scheme.pt.pt_comp,image]
      exact y.property⟩
    continuous_toFun := continuous_induced_rng.mpr (j.continuous_pt.comp continuous_subtype_val) }
  let v := ContinuousMap.const (Scheme.Hom.An (𝟙 (Sp L)) t) y
  have cart : TopCart (TopSite.map u) (relMap g (Category.comp_id g) t)
      (relMap f w s) (TopSite.map v) := by
    refine TopCart.of_right ?_ (inc_cart f w s) v.continuous ?_
    · rw [show (inc π' s).pt ∘ (TopSite.map v).pt = i.pt ∘ (inc (𝟙 _) t).pt from
        funext (fun x => (val x).symm)]
      exact (inc_cart g (Category.comp_id g) t).paste_horiz sq.topCart_pt
    · exact fun x => Subtype.ext (image x)
  have : IsSFT g := MorphismProperty.of_isPullback (P := @IsSFT) sq inferInstance
  exact ((fiber cart (idAn t) rfl).cancelLeft (h := relComm f w s)).symm.trans
    ((Sound.horizontal (rel_naturality j u (fun _ => rfl)).symm
      (rel_naturality i v val).symm).trans
      ((sound_field g t).cancelLeft (h := EtSite.cart sq)))

/-- A useful formulation of genericity: the point lifts through a strict
localization which is a field. -/
def HasLift (y : Y.pt ℂ) :=
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L)
    (i : Sp L ⟶ Y) (_ : StrictUniqueLift i)
    (t : (Sp L).pt ℂ), i.pt t = y

omit [ArtinComparison] [EtaleAnFacts] in
lemma HasLift.map {y : Y.pt ℂ} (hy : HasLift y) (i : Y ⟶ Z) [StrictUniqueLift i] :
    HasLift (i.pt y) := by
  obtain ⟨L,hl,hc,g,hg,t,rfl⟩ := hy
  exact ⟨L,hl,hc,g ≫ i,inferInstance,t,by rw [Scheme.pt.pt_comp]⟩

open IsLocalRing

omit [ArtinComparison] [EtaleAnFacts] in
lemma hasLift (y : Y.pt ℂ) (hf : IsField (Y.Os y.support)) :
    HasLift y := by
  let b := toGeomPt y
  have h : IsField b.O := by
    rw [isField_iff_maximalIdeal_eq, ← b.map_maximalIdeal,
      show maximalIdeal (Y.Os b.center) = ⊥ from
        isField_iff_maximalIdeal_eq.mp ((show b.center = y.support from center_eq_support y) ▸ hf),
      Ideal.map_bot]
  let := h.toField
  let t : (Sp b.O).pt ℂ := ⟨Sp.map b.val⟩
  have := t.toRingHom.charZero
  have : IsSepClosed b.O := isSepClosed_transfer
    (RingEquiv.ofBijective (residue b.O) ⟨(residue b.O).injective,residue_surjective⟩)
  exact ⟨b.O, inferInstance, inferInstance,b.locMap,inferInstance,t,
    Scheme.pt.ext b.val_locMap⟩

variable [EtLocalBC.{0}]

lemma reflectLift (w : f ≫ π' = π) [IsSFT f]
    (y : π'.An s) (fiber : Fibered m (relMap f w s) y)
    (hy : HasLift y.val) :
    Sound m (relComm f w s) y := by
  obtain ⟨L,hl,hc,i,hi,t,e⟩ := hy
  have sq := IsPullback.of_hasPullback f i
  exact (reflect w y fiber t e sq).mpr
    ((sound_iff m _).mpr (EtLocalBC.bc sq (bounded ..)) _)

omit [EtLocalBC.{0}] [EtaleAnFacts] [ArtinComparison] in
lemma hasLift_generic (y : Y.pt ℂ) [IsIntegral Y]
    (hy : y.support = genericPoint Y) : HasLift y :=
  hasLift y (hy ▸ Field.toIsField Y.functionField)

variable {K : Type} [Field K]

lemma reflect_base (f : X ⟶ Sp K) [IsSFT f] (s : (Sp K).pt ℂ)
    (x : Scheme.Hom.An (𝟙 _) s) :
    Sound m (relComm f (Category.comp_id f) s) x := by
  have := id_subsingleton s
  exact reflectLift (Category.comp_id f) x (fibered_subsingleton m _ x)
    (hasLift_generic _ (Subsingleton.elim ..))

variable [ArtinProper.{1}]

lemma proper_base_acyclic
    {π : X ⟶ Sp K} {π' : Y ⟶ Sp K}
    (s : (Sp K).pt ℂ) (w : f ≫ π' = π)
    [IsProper π'] [IsSFT π] :
    (bc m (relComm f w s)).hom.rg.Qiso := by
  refine Sound.rg _ (relComm π' (Category.comp_id π') s)
    (fun p => (Sound.vertical ?_ ?_).mpr (reflect_base π s p)) ?_
    (idAn_center s (idAn s))
  · exact TopSite.geom_ext fun _ =>
      letI := id_subsingleton s
      Subsingleton.elim (α := Scheme.Hom.An (𝟙 _) s) _ _
  · rw [← w, EtSite.map_comp]
  · have hk : (Coeff m (EtSite X)).KilledBy m := .of_scalar
    exact ArtinProper.relative _ _ _ ((bounded ..).Rpush _)
      ((hk.Rpush _).isTorsion (NeZero.pos m))

/-- On an open of a proper base, if the topological fiber computation
is correct, and at all but countably many points we can run strict
localization, then relative comparison is an isomorphism throughout
that open (and so étale fiber computation too). -/
lemma on_open {π : X ⟶ Sp K} {π' : Y ⟶ Sp K}
    (w : f ≫ π' = π)
    [IsProper π'] [IsSFT π] [IsSFT f] {s : (Sp K).pt ℂ}
    {U : Set (π'.An s)} (hu : IsOpen U)
    (hc : {y ∈ U | ¬HasLift y.val}.Countable)
    (fiber : ∀ y ∈ U, Fibered m (relMap f w s) y)
    {y} (hy : y ∈ U) :
    Sound m (relComm f w s) y :=
  Sound.cutoff _ (proper_base_acyclic s w) (hu.mem_nhds hy) hc
    (fun z hz hn => reflectLift w z (fiber z hz) (not_not.mp (fun h => hn ⟨hz,h⟩)))

/-- Robust form of the topological fiber computation: same after
replacing the base by an ambient space containing it as open subspace. -/
def Around (m : ℕ) {M B : Type} [TopologicalSpace M] [TopologicalSpace B]
    (g : Geom (TopSite M) (TopSite B)) (y : B) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] (j : Geom (TopSite B) (TopSite P)),
    IsOpenEmbedding j → Fibered m (j.comp g) (j y)

def Compactifies (p : Y ⟶ Sp K) : Prop :=
  ∃ (P : Scheme) (q : P ⟶ Sp K) (j : Y ⟶ P), IsProper q ∧ IsOpenImmersion j ∧ j ≫ q = p

theorem stalk_of_compactification {π : X ⟶ Sp K} {p : Y ⟶ Sp K}
    (w : f ≫ p = π) [IsSFT π] (h : Compactifies p) {s : (Sp K).pt ℂ}
    (hc : {y : p.An s | ¬HasLift y.val}.Countable)
    (fiber : ∀ y, Around m (relMap f w s) y)
    (y : p.An s) [IsAlgClosed L]
    {i : Sp L ⟶ Y} (t : (Sp L).pt ℂ) (he : i.pt t = y.val)
    {j : Z ⟶ X} {g : Z ⟶ Sp L} (sq : IsPullback j g f i) :
    Sound m (EtSite.cart sq) (toGeomPt t) := by
  obtain ⟨P,q,u,hq,hu,e⟩ := h
  let a := relMap u e s
  have ha : IsOpenEmbedding a := u.isOpenEmbedding_an e
  have w' : (f ≫ u) ≫ q = π := by rw [Category.assoc,e,w]
  have : IsSFT ((f ≫ u) ≫ q) := by rw [w']; infer_instance
  have := IsSFT.of_comp (f ≫ u) q
  have hb : ∀ z ∈ Set.range a, Fibered m (relMap (f ≫ u) w' s) z := by
    rintro _ ⟨z,rfl⟩
    have eq : relMap (f ≫ u) w' s = a.comp (relMap f w s) :=
      TopSite.geom_ext fun x => Subtype.ext (Scheme.pt.pt_comp ..)
    rw [eq]
    exact @fiber z _ _ a ha
  have arch := on_open w' ha.isOpen_range
    ((hc.image a).mono (by
      rintro _ ⟨⟨z,rfl⟩,hz⟩
      exact ⟨z,fun h => hz (h.map u),rfl⟩)) hb (Set.mem_range_self y)
  have openSq : IsPullback (𝟙 X) f (f ≫ u) u :=
    .mk' (by simp) (by simp) (by
      intro T l r hr
      exact ⟨l,by simp,(cancel_mono u).mp (by simpa using hr)⟩)
  have big : IsPullback (j ≫ 𝟙 X) g (f ≫ u) (i ≫ u) := sq.paste_horiz openSq
  have Et := (reflect w' (a y) (@hb _ (Set.mem_range_self y)) t
    (by rw [Scheme.pt.pt_comp,he]; rfl) big).mp arch
  have openBC := (sound_iff m _).mpr (EtLocalBC.bc_etale openSq _)
  exact ((openBC _).cancelRight (h' := EtSite.cart sq)).mp
    ((Sound.horizontal (EtSite.map_comp ..) (EtSite.map_comp ..)).mp Et)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
