module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Family
import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Opens of the affine line

Coordinate calculations for changes of base (unbundled version
of Curves.Line). The `Over` relation describes changes of base
keeping parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Polynomial AlgebraicGeometry CategoryTheory

variable {K k l : Type} [Field K] [Field k] [Field l] {D : K[X]} {E : k[X]} {G : l[X]}
  {i : K →+* k} {j : k →+* l}

namespace Loc

abbrev c (D : K[X]) := algebraMap K (Loc D)
abbrev pol (D : K[X]) := algebraMap K[X] (Loc D)

lemma pol_C (D : K[X]) (a : K) : pol D (C a) = c D a :=
  (IsScalarTower.algebraMap_apply K K[X] _ a).symm

lemma domain (h : D ≠ 0) : IsDomain (Loc D) := by
  let L : Curves.Line K := ⟨D, h⟩
  exact inferInstanceAs (IsDomain L.R)

lemma principal (h : D ≠ 0) : IsPrincipalIdealRing (Loc D) := by
  let L : Curves.Line K := ⟨D, h⟩
  exact inferInstanceAs (IsPrincipalIdealRing L.R)

lemma injective (h : D ≠ 0) : Function.Injective (pol D) :=
  (Curves.Line.injective ⟨D, h⟩)

lemma unit (D : K[X]) : IsUnit (pol D D) :=
  IsLocalization.Away.algebraMap_isUnit D

variable {A : Type} [CommRing A]

lemma ext {r s : Loc D →+* A} (hc : ∀ a, r (c D a) = s (c D a))
    (hu : r (coord D) = s (coord D)) : r = s := by
  refine IsLocalization.ringHom_ext (Submonoid.powers D)
    (Polynomial.ringHom_ext (fun a => ?_) hu)
  simpa only [RingHom.comp_apply, pol_C] using hc a

lemma poly (r : Loc D →+* A) :
    r.comp (pol D) = eval₂RingHom (r.comp (c D)) (r (coord D)) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [pol_C]
  · simp [coord, pol]

lemma eval_unit (r : Loc D →+* A) :
    IsUnit (D.eval₂ (r.comp (c D)) (r (coord D))) := by
  rw [← coe_eval₂RingHom, ← poly]
  exact (unit D).map r

lemma lift {φ : K[X] →+* A} (h : IsUnit (φ D)) :
    ∃ r : Loc D →+* A, r.comp (pol D) = φ :=
  ⟨IsLocalization.Away.lift D h, RingHom.ext (IsLocalization.Away.lift_eq D h)⟩

lemma points (D : K[X]) (i : K →+* A) (x : A) :
    IsUnit (D.eval₂ i x) ↔ ∃ r : Loc D →+* A, r.comp (c D) = i ∧ r (coord D) = x := by
  constructor
  · intro h
    obtain ⟨r, e⟩ := lift (φ := eval₂RingHom i x) h
    exact ⟨r, RingHom.ext fun a => by simpa [pol_C] using RingHom.congr_fun e (C a),
      by simpa using RingHom.congr_fun e X⟩
  · rintro ⟨r, rfl, rfl⟩
    exact eval_unit r

lemma value {t : K} (h : D.eval t ≠ 0) :
    ∃ r : Loc D →+* K, r.comp (c D) = RingHom.id _ ∧ r (coord D) = t := by
  rw [← points, eval₂_id]
  exact h.isUnit

lemma flat_of_injective {r : Loc D →+* A} (hd : D ≠ 0) [IsDomain A]
    (hr : Function.Injective (r.comp (pol D))) : r.Flat := by
  have hinj : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (Submonoid.powers D) x
    change x * pol D b = pol D a at e
    have ha : a = 0 := hr (by rw [RingHom.comp_apply, ← e, map_mul, hx, zero_mul, map_zero])
    exact (IsLocalization.map_units (Loc D) b).mul_left_eq_zero.mp (by rw [e, ha, map_zero])
  let := r.toAlgebra
  have := domain hd
  have := principal hd
  have : Module.IsTorsionFree (Loc D) A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  exact inferInstanceAs (Module.Flat (Loc D) A)

end Loc

structure Over (i : K →+* k) (r : Loc D →+* Loc E) : Prop where
  c (a) : r (Loc.c D a) = Loc.c E (i a)
  u : r (coord D) = coord E

abbrev LocSub {E : K[X]} := Over (D := D) (E := E) (RingHom.id K)

namespace Over

variable {r : Loc D →+* Loc E}

lemma id (D : K[X]) : LocSub (RingHom.id (Loc D)) := ⟨fun _ => rfl, rfl⟩

lemma comp {s : Loc E →+* Loc G} (g : Over j s) (h : Over i r) :
    Over (j.comp i) (s.comp r) :=
  ⟨fun a => by rw [RingHom.comp_apply, h.c, g.c]; rfl,
    by rw [RingHom.comp_apply, h.u, g.u]⟩

lemma unique {r' : Loc D →+* Loc E} (h : Over i r) (g : Over i r') : r = r' :=
  Loc.ext (fun a => (h.c a).trans (g.c a).symm) (h.u.trans g.u.symm)

lemma iff_poly :
    Over i r ↔ r.comp (Loc.pol D) = (Loc.pol E).comp (mapRingHom i) := by
  constructor
  · intro h
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [Loc.pol_C, h.c]
    · simpa using h.u
  · intro e
    exact ⟨fun a => by simpa [Loc.pol_C] using RingHom.congr_fun e (C a),
      by simpa using RingHom.congr_fun e X⟩

lemma of_dvd (h : D.map i ∣ E) : ∃ r : Loc D →+* Loc E, Over i r := by
  simp_rw [iff_poly]
  exact Loc.lift (isUnit_of_dvd_unit (map_dvd (Loc.pol E) h) (Loc.unit E))

lemma sub {E : K[X]} (h : D ∣ E) : ∃ r : Loc D →+* Loc E, LocSub r :=
  of_dvd (by simpa)

lemma flat (h : Over i r) (hd : D ≠ 0) (he : E ≠ 0) : r.Flat := by
  have := Loc.domain he
  refine Loc.flat_of_injective hd ?_
  rw [iff_poly.mp h]
  exact (Loc.injective he).comp (Polynomial.map_injective i i.injective)

lemma here (h : Over i r) {t : K} (ht : E.eval (i t) ≠ 0) : D.eval t ≠ 0 := by
  obtain ⟨s, sc, su⟩ := Loc.value ht
  have hc : (s.comp r).comp (Loc.c D) = i :=
    RingHom.ext fun a => by
      simpa [h.c] using RingHom.congr_fun sc (i a)
  have hu := Loc.eval_unit (s.comp r)
  rw [hc, RingHom.comp_apply, h.u, su, eval₂_at_apply] at hu
  exact fun e => hu.ne_zero (by rw [e, map_zero])

end Over

lemma Loc.substitution (D : K[X]) (h : D ≠ 0) (i : K →+* k) (a b : k) (ha : a ≠ 0) :
    let φ := eval₂RingHom (C.comp i) (C a * X + C b)
    φ D ≠ 0 ∧ ∀ t, (φ D).eval t = D.eval₂ i (a * t + b) := by
  dsimp only
  rw [coe_eval₂RingHom, ← eval₂_map]
  change (D.map i).comp _ ≠ 0 ∧ ∀ t, ((D.map i).comp _).eval t = _
  constructor
  · refine fun h0 => ?_
    obtain ⟨_, e⟩ := (comp_eq_zero_iff.mp h0).resolve_left (Polynomial.map_ne_zero h)
    exact not_le_of_gt zero_lt_one (by
      rw [← degree_linear (b := b) ha, e]
      exact degree_C_le)
  · simp [eval_comp, eval_map]

open Loc (c pol)

/-- Substitution centered on t and t'. -/
structure Centered (i : K →+* k) (t : K) (t' a : k)
    (r : Loc D →+* Loc E) : Prop where
  c (b) : r (Loc.c D b) = Loc.c E (i b)
  u : r (coord D) = Loc.c E (i t) + Loc.c E a * (coord E - Loc.c E t')

namespace Centered
variable {r : Loc D →+* Loc E} {t : K} {t' a : k}

lemma unique (h : Centered i t t' a r) {r' : Loc D →+* Loc E}
    (g : Centered i t t' a r') : r = r' :=
  Loc.ext (fun b => (h.c b).trans (g.c b).symm) (h.u.trans g.u.symm)

lemma comp (h : Centered i t t' a r)
    {t'' a' : l} {s : Loc E →+* Loc G} (g : Centered j t' t'' a' s) :
    Centered (j.comp i) t t'' (j a * a') (s.comp r) := by
  refine ⟨fun b => by rw [RingHom.comp_apply, h.c, g.c]; rfl, ?_⟩
  rw [RingHom.comp_apply, h.u, map_add, map_mul, map_sub, g.u, g.c, g.c, g.c,
    add_sub_cancel_left, ← mul_assoc, ← map_mul]
  rfl

lemma iff_sub {E : K[X]} (r : Loc D →+* Loc E) (t : K) :
    Centered (RingHom.id K) t t 1 r ↔ LocSub r :=
  ⟨fun h => ⟨h.c, by rw [h.u]; simp⟩, fun h => ⟨h.c, by rw [h.u]; simp⟩⟩

lemma pre (h : Centered i t t' a r) {D' : K[X]} {f : Loc D' →+* Loc D}
    (hf : LocSub f) : Centered i t t' a (r.comp f) := by
  simpa using ((iff_sub f t).mpr hf).comp h

lemma post (h : Centered i t t' a r) {E' : k[X]} {f : Loc E →+* Loc E'}
    (hf : LocSub f) : Centered i t t' a (f.comp r) := by
  simpa using h.comp ((iff_sub f t').mpr hf)

lemma attain (i : K →+* k) (t' a : k) (ha : a ≠ 0) (ht : D.eval t ≠ 0)
    (E : k[X]) (ht' : E.eval t' ≠ 0) :
    ∃ (E' : k[X]) (_ : E'.eval t' ≠ 0) (f : Loc E →+* Loc E') (_ : LocSub f)
      (r : Loc D →+* Loc E'), Centered i t t' a r := by
  let φ := eval₂RingHom (C.comp i) (C a * X + C (i t - a * t'))
  let E' := E * φ D
  have hd : D ≠ 0 := by rintro rfl; simp at ht
  have he : E'.eval t' ≠ 0 := by
    rw [eval_mul, (Loc.substitution D hd i a _ ha).2 t', add_sub_cancel, eval₂_at_apply]
    exact mul_ne_zero ht' ((_root_.map_ne_zero i).mpr ht)
  obtain ⟨f, hf⟩ := Over.sub (show E ∣ E' by exact dvd_mul_right ..)
  obtain ⟨r, hr⟩ := Loc.lift (φ := (pol E').comp φ) (D := D)
    (isUnit_of_dvd_unit (map_dvd (pol E') (dvd_mul_left (φ D) E)) (Loc.unit E'))
  refine ⟨E', he, f, hf, r, fun b => ?_, ?_⟩
  · simpa [φ, Loc.pol_C] using RingHom.congr_fun hr (C b)
  · rw [show r (coord D) = pol E' (φ X) from RingHom.congr_fun hr X]
    simp [φ, Loc.pol_C]
    rw [show pol E' X = coord E' from rfl]
    ring

end Centered

namespace Loc

/-! ## Schemes -/

lemma inclusion (D : K[X]) : IsOpenImmersion (Sp.map (pol D)) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away D))))
  infer_instance

attribute [local instance] inclusion

lemma range (D : K[X]) : (Sp.map (pol D)).opensRange = PrimeSpectrum.basicOpen D :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of K[X]) D

lemma restriction {E : K[X]} {r : Loc D →+* Loc E} (h : LocSub r) :
    IsOpenImmersion (Sp.map r) := by
  have : IsOpenImmersion (Sp.map r ≫ Sp.map (pol D)) := by
    rw [← Sp.map_comp, Over.iff_poly.mp h, mapRingHom_id, RingHom.comp_id]
    infer_instance
  exact IsOpenImmersion.of_comp _ (Sp.map (pol D))

lemma pullback (D : K[X]) (φ : K[X] →+* k[X]) :
    ∃ r : Loc D →+* Loc (φ D), r.comp (pol D) = (pol (φ D)).comp φ ∧
      IsPullback (Sp.map r) (Sp.map (pol (φ D))) (Sp.map (pol D)) (Sp.map φ) := by
  obtain ⟨r, e⟩ := lift (φ := (pol (φ D)).comp φ) (D := D) (unit (φ D))
  refine ⟨r, e, IsOpenImmersion.isPullback _ _ _ _ ?_ ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_comp, e]
  · rw [range, range]
    rfl

open PrimeSpectrum in
lemma presentations {S : Scheme.{0}} (ι : S ⟶ Sp K[X]) (hne : Nonempty S)
    (op : IsOpenImmersion ι) :
    ∃ (D : K[X]) (_ : D ≠ 0) (e : Sp (Loc D) ≅ S), e.hom ≫ ι = Sp.map (pol D) := by
  let U : Set (PrimeSpectrum K[X]) := Set.range ι
  obtain ⟨s, hs⟩ := (isClosed_iff_zeroLocus Uᶜ).mp ι.opensRange.2.isClosed_compl
  obtain ⟨D, hD⟩ := (inferInstance : (Ideal.span s).IsPrincipal).principal
  rw [← zeroLocus_span, hD, zeroLocus_span] at hs
  have e : Set.range ι = (basicOpen D : Set (PrimeSpectrum K[X])) := by
    rw [show Set.range ι = Uᶜᶜ from (compl_compl U).symm, hs]
    ext x; simp [mem_zeroLocus]
  have hd : D ≠ 0 := by
    rintro rfl
    rw [basicOpen_zero] at e
    exact Set.range_nonempty ι |>.ne_empty e
  have hr : Set.range (Sp.map (pol D)) = Set.range ι := by
    rw [e, ← range]
    rfl
  exact ⟨D, hd, IsOpenImmersion.isoOfRangeEq _ _ hr,
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr⟩

lemma families (D : K[X]) (d : ℕ) {Y : Scheme.{0}} (π : Y ⟶ Sp (Loc D))
    (sm : SmoothOfRelativeDimension d π) :
    IsAffineHom π ↔ IsAffine Y ∧ IsSFT π :=
  have := SmoothOfRelativeDimension.smooth d π
  ⟨fun _ => ⟨isAffine_of_isAffineHom π, IsSFT.mk⟩, fun ⟨_, _⟩ => isAffineHom_of_isAffine π⟩

end Loc

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {f : A →+* B} {g : B →+* C} {h : A →+* C}
  {X : SchFT A} {Y : SchFT B} {Z : SchFT C}

def cartComp (c : SFT.Cart (Sp.map f) Y X) (d : SFT.Cart (Sp.map g) Z Y) :
    SFT.Cart (Sp.map (g.comp f)) Z X :=
  (d.comp c).cast (Sp.map_comp ..).symm

lemma cartLift (c : SFT.Cart (Sp.map f) Y X) (d : SFT.Cart (Sp.map h) Z X)
    (e : g.comp f = h) :
    ∃ r : SFT.Cart (Sp.map g) Z Y, r.hom ≫ c.hom = d.hom := by
  subst h
  have w : d.hom ≫ X.π = Z.π ≫ Sp.map g ≫ Sp.map f := by
    rw [d.pb.w, Sp.map_comp]
  obtain ⟨s, hs, hs'⟩ := c.pb.exists_lift d.hom (Z.π ≫ Sp.map g)
    (w.trans (Category.assoc ..).symm)
  exact ⟨⟨s, IsPullback.of_right (by rw [hs, ← Sp.map_comp]; exact d.pb) hs' c.pb⟩, hs⟩

end

namespace Family

variable {d : ℕ}

section
variable (F : Family K d)

lemma smooth : Smooth F.space.π :=
  have := F.sm
  SmoothOfRelativeDimension.smooth d _

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma cart_geo {A : Type} [CommRing A] {r : F.R →+* A} {Y : SchFT A}
    (p : SFT.Cart (Sp.map r) Y F.space) :
    IsAffine Y.X ∧ SmoothOfRelativeDimension d Y.π := by
  have := F.affine
  have : IsAffineHom Y.π := MorphismProperty.of_isPullback p.pb (isAffineHom_of_isAffine _)
  exact ⟨isAffine_of_isAffineHom Y.π, MorphismProperty.of_isPullback p.pb F.sm⟩

def changeBase (r : F.R →+* Loc E) (he : E ≠ 0) : Family k d :=
  ⟨E, he, _, (F.cart_geo (F.space.cart (Sp.map r))).1, (F.cart_geo (F.space.cart _)).2⟩

abbrev pullback (r : F.R →+* Loc E) (he : E ≠ 0) :
    SFT.Cart (Sp.map r) (F.changeBase r he).space F.space :=
  F.space.cart _

end

variable {F G H : Family K d}

lemma restricts {r : F.R →+* G.R} (p : SFT.Cart (Sp.map r) G.space F.space)
    (h : LocSub r) : G.Restricts F :=
  ⟨r, h.u, h.c, ⟨p⟩⟩

namespace Restricts

lemma by_some (h : G.Restricts F) :
    ∃ r : F.R →+* G.R, LocSub r ∧ Nonempty (SFT.Cart (Sp.map r) G.space F.space) := by
  obtain ⟨r, ru, rc, p⟩ := h
  exact ⟨r, ⟨rc, ru⟩, p⟩

lemma refl (F : Family K d) : F.Restricts F :=
  restricts (by rw [Sp.map_id]; exact SFT.Cart.id _) (Over.id F.D)

lemma trans (h : H.Restricts G) (h' : G.Restricts F) : H.Restricts F := by
  obtain ⟨r, hr, ⟨p⟩⟩ := h.by_some
  obtain ⟨s, hs, ⟨q⟩⟩ := h'.by_some
  exact restricts (cartComp q p) (hr.comp hs)

lemma here (h : G.Restricts F) {t : K} : G.Here t → F.Here t := by
  obtain ⟨r, hr, _⟩ := h.by_some
  exact hr.here

end Restricts

/-- Given a centered map to another family, we can pass to a
centered map after shrinking the source, compatible with restriction. -/
lemma Restricts.align {J : Family k d} (h : G.Restricts F)
    {r : F.R →+* J.R} (q : SFT.Cart (Sp.map r) J.space F.space)
    {t : K} {t' a : k} (ha : a ≠ 0)
    (hr : Centered i t t' a r) (ht : G.Here t) (hj : J.Here t') :
    ∃ M : Family k d, M.Restricts J ∧ M.Here t' ∧
      ∃ g : G.R →+* M.R, Centered i t t' a g ∧ Nonempty (SFT.Cart (Sp.map g) M.space G.space) := by
  obtain ⟨s, hs, ⟨p⟩⟩ := h.by_some
  obtain ⟨D, hd, f, hf, g, hg⟩ := Centered.attain i t' a ha ht J.D hj
  have ne : D ≠ 0 := by rintro rfl; simp at hd
  refine ⟨J.changeBase f ne, restricts (J.pullback f ne) hf, hd, g, hg, ?_⟩
  have e := (hg.pre hs).unique (hr.post hf)
  obtain ⟨p', _⟩ := cartLift p (cartComp q (J.pullback f ne)) e
  exact ⟨p'⟩

lemma Restricts.align_one {J : Family k d} (h : G.Restricts F)
    {r : F.R →+* J.R} (q : SFT.Cart (Sp.map r) J.space F.space)
    (hr : Over i r) (ht : G.Here 1) (hj : J.Here 1) :
    ∃ M : Family k d, M.Restricts J ∧ M.Here 1 ∧
      ∃ g : G.R →+* M.R, Over i g ∧ Nonempty (SFT.Cart (Sp.map g) M.space G.space) := by
  have hr' : Centered i 1 1 1 r := ⟨hr.c, by rw [hr.u]; simp⟩
  obtain ⟨M, hM, hm, g, hg, c⟩ := h.align q one_ne_zero hr' ht hj
  exact ⟨M, hM, hm, g, ⟨hg.c, by rw [hg.u]; simp⟩, c⟩

lemma centered (F : Family K d) {t : K} (ht : F.Here t)
    (i : K →+* k) (t' a : k) (ha : a ≠ 0) :
    ∃ (J : Family k d) (_ : J.Here t') (r : F.R →+* J.R),
      Centered i t t' a r ∧ Nonempty (SFT.Cart (Sp.map r) J.space F.space) := by
  obtain ⟨D, hd, _, _, g, hg⟩ := Centered.attain i t' a ha ht 1 (by simp)
  have ne : D ≠ 0 := by rintro rfl; simp at hd
  exact ⟨F.changeBase g ne, hd, g, hg, ⟨F.pullback g ne⟩⟩

end Family

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
