module

public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.EtaleVClosed
public import Mathlib.RingTheory.FinitePresentation

/-!
# Spreading points through finitely presented affine maps
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory AG Space CommAlgCat Filter

variable {k : Type} [CommRing k] {I : Type} {U : UFrame I}
  {A R B : CommAlgCat.{0} k}

attribute [local instance] externalAlg

open MvPolynomial in
theorem spread (f : R ⟶ B) (hf : f.hom.toRingHom.FinitePresentation)
    (x : B ⟶ U.up A) (g : R ⟶ PowAlg I A)
    (h : f ≫ x = g ≫ U.ult A) :
    ∃ xs, U.Rep (X := Spec B) x xs ∧ ∀ᶠ i in U.f, f ≫ xs i = g ≫ proj A i := by
  let := f.hom.toAlgebra
  obtain ⟨n, p, surj, s, hs⟩ := hf.out
  have hC r : p (C r) = f r := p.commutes r
  let y := eval₂Hom g.hom.toRingHom (fun i => (x (p (X i))).rep)
  have eq : x.hom.toRingHom.comp p.toRingHom = U.clsHom.comp y := by
    refine ringHom_ext (fun r => ?_) (fun i => ?_)
    · change x (p (C r)) = U.clsHom (eval₂Hom _ _ _)
      rw [eval₂Hom_C, hC]
      exact ConcreteCategory.congr_hom h r
    · change x (p (X i)) = U.clsHom (eval₂Hom _ _ _)
      rw [eval₂Hom_X']
      exact (Germ.cls_rep _).symm
  have he a : x (p a) = U.cls (y a) := DFunLike.congr_fun eq a
  have ev : ∀ᶠ i in U.f, ∀ a ∈ s, y a i = 0 := by
    rw [eventually_all_finset]
    intro a ha
    have hh : a ∈ RingHom.ker p.toRingHom := by
      rw [← hs]
      exact Submodule.subset_span ha
    rw [← U.cls_eq]
    change p a = 0 at hh
    rw [← he, hh]
    exact x.hom.map_zero
  have ex : ∀ᶠ i in U.f, ∃ φ : B ⟶ A, (∀ a, φ (p a) = y a i) ∧ f ≫ φ = g ≫ proj A i := by
    filter_upwards [ev] with i hi
    let z := (proj A i).hom.toRingHom.comp y
    have hz : RingHom.ker p.toRingHom ≤ RingHom.ker z := by
      rw [← hs, Ideal.span_le]
      exact fun a ha => hi a ha
    let d := p.toRingHom.liftOfSurjective surj ⟨z, hz⟩
    have hd a : d (p a) = y a i := p.toRingHom.liftOfSurjective_comp_apply surj ⟨z, hz⟩ a
    have he r : d (f r) = (g ≫ proj A i) r := by
      rw [← hC, hd]
      unfold y
      rw [eval₂Hom_C]
      rfl
    refine ⟨ofHom {
      __ := d
      commutes' x := by
        rw [← f.hom.commutes x]
        exact (he _).trans ((g ≫ proj A i).hom.commutes _)
    }, hd, ?_⟩
    ext r; exact he r
  have : Nonempty (B ⟶ A) := by obtain ⟨_, φ, _⟩ := ex.exists; exact ⟨φ⟩
  obtain ⟨xs, hxs⟩ := U.eventually_exists.mp ex
  refine ⟨xs, rep_affine.mpr (fun b => ?_), hxs.mono (fun _ h => h.2)⟩
  obtain ⟨a, rfl⟩ := surj b
  rw [he, U.cls_eq]
  exact hxs.mono fun _ h => (h.1 _).symm

lemma RepExact.affine (U : UFrame I) (A B : CommAlgCat.{0} k)
    [hp : Algebra.FinitePresentation k B] : U.RepExact A (Spec B) where
  reps x := by
    change B ⟶ U.up A at x
    let f : CommAlgCat.of k k ⟶ B := ofHom (Algebra.ofId k B)
    let g : CommAlgCat.of k k ⟶ PowAlg I A := ofHom (Algebra.ofId k _)
    have he : f ≫ x = g ≫ U.ult A := by
      ext
    obtain ⟨xs, h₁, _⟩ := spread f (RingHom.finitePresentation_algebraMap.mpr hp) x g he
    exact ⟨xs, h₁⟩
  realize xs := ⟨_, family xs, rfl, .of_forall fun _ => rfl⟩
  eq_iff {x y xs ys} hx hy := by
    change B ⟶ _ at x y
    change I → (B ⟶ A) at xs ys
    have h (b) : x b = y b ↔ ∀ᶠ i in U.f, xs i b = ys i b := by
      rw [rep_affine.mp hx, rep_affine.mp hy, U.cls_eq]
    constructor
    · intro e
      obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
      filter_upwards [(eventually_all_finset s).mpr (fun b _ => (h b).mp (by rw [e]))] with i hi
      change xs i = ys i
      have he : (xs i).hom = (ys i).hom :=
        AlgHom.ext_of_adjoin_eq_top hs fun b hb => hi b hb
      ext b; exact DFunLike.congr_fun he b
    · intro e
      change x = y
      ext b
      exact (h b).mpr (e.mono fun _ hi => ConcreteCategory.congr_hom hi b)

open IsLocalRing

variable {X Y : Space k} {f : Y ⟶ X}

private lemma chart_lift [IsLocalRing A] (c : Chart X) (x : X A)
    (h : point x (closedPoint A) ∈ c.range) :
    ∃ a : c.A ⟶ A, c.ι.app a = x := by
  refine c.openImm.exists_lift_point x (fun p => ?_)
  rw [c.range_ptMap]
  exact ((specializes_closedPoint p).map (continuous_point x)).mem_open c.isOpen_range h

/-- Spread along a representable locally finitely presented map. -/
lemma Rep.lift [IsLocalRing (U.up A)] (hf : LocallyFinitePresentation f)
    {y : Y (U.up A)} {xs : I → X A} (hx : U.Rep (f.app y) xs) :
    ∃ ys, U.Rep y ys ∧ ∀ᶠ i in U.f, f.app (ys i) = xs i := by
  obtain ⟨t, h₁, h₂⟩ := hx
  let j := ofPoint t
  let z : pb f j (U.up A) := ⟨⟨y, U.ult A⟩, h₁.symm⟩
  have : IsScheme (pb f j) := hf.representable (pb.isPullback f j)
  obtain ⟨c, hc⟩ := Chart.cover (point z (closedPoint _))
  obtain ⟨a, ha⟩ := chart_lift c z hc
  have eq : c.x.1.2 ≫ a = U.ult A := congrArg (pb.snd f j).app ha
  obtain ⟨as, hrep, he⟩ := spread _ (hf.charts.test j _ c.isChart) a (𝟙 _) eq
  have hrep' := hrep.app c.ι
  rw [ha] at hrep'
  refine ⟨_, hrep'.app (pb.fst f j), ?_⟩
  filter_upwards [he, h₂] with i hi he'
  let b := c.ι.app (as i)
  have eb : b.1.2 = proj A i := hi
  exact b.2.trans ((congrArg j.app eb).trans he')

private lemma compact_of_qc (h : IsQuasiCompact X) : CompactSpace X.Pt := by
  obtain ⟨ι, _, _, x, hx⟩ := h
  refine ⟨?_⟩
  rw [← Set.eq_univ_of_forall (fun p => Set.mem_iUnion.mpr (hx p))]
  exact isCompact_iUnion fun i => isCompact_range (continuous_point (x i))

private lemma ae_chart [IsLocalRing A] [IsScheme X] [CompactSpace X.Pt]
    (U : UFrame I) (xs : I → X A) :
    ∃ c : Chart X, ∀ᶠ i in U.f, ∃ a : c.A ⟶ A, c.ι.app a = xs i := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.ultrafilter_le_nhds'
    (U.ultra.map fun i => point (xs i) (closedPoint A)) univ_mem
  obtain ⟨c, hc⟩ := Chart.cover p
  exact ⟨c, (show ∀ᶠ i in U.f, point (xs i) (closedPoint A) ∈ c.range from
    hp (c.isOpen_range.mem_nhds hc)).mono (fun _ hi => chart_lift c _ hi)⟩

private lemma ev_ex {S : Type*} {p : I → S → Prop} (h : ∀ᶠ i in U.f, ∃ s, p i s) :
    ∃ s : I → S, ∀ᶠ i in U.f, p i (s i) := by
  have : Nonempty S := by obtain ⟨_, s, _⟩ := h.exists; exact ⟨s⟩
  exact U.eventually_exists.mp h

private lemma rep_of_qc [IsLocalRing A] [IsScheme X] (h : IsQuasiCompact X)
    (U : UFrame I) (xs : I → X A) :
    ∃ x, U.Rep x xs := by
  have := compact_of_qc h
  obtain ⟨c, hc⟩ := ae_chart U xs
  obtain ⟨as, ha⟩ := ev_ex hc
  refine ⟨_, c.ι.app (family as), rfl, ?_⟩
  exact ha.mono fun i hi => (c.ι.naturality _ _).symm.trans hi

/-- Reverse-direction lift along representable qc map. -/
lemma Rep.lift_ae [IsLocalRing A] (hf : Representable f) (qc : QuasiCompact f)
    {ys : I → Y A} {x : X (U.up A)} (hx : U.Rep x (fun i => f.app (ys i))) :
    ∃ y, U.Rep y ys ∧ f.app y = x := by
  obtain ⟨t, rfl, h₂⟩ := hx
  let j := ofPoint t
  obtain ⟨zs, hzs⟩ := ev_ex (p := fun i (z : pb f j A) =>
    z.1.1 = ys i ∧ z.1.2 = proj A i) (h₂.mono fun i hi => ⟨⟨⟨_, _⟩, hi.symm⟩, rfl, rfl⟩)
  have : IsScheme (pb f j) := hf (pb.isPullback f j)
  obtain ⟨z, hz⟩ := rep_of_qc (qc (pb.isPullback f j)) U zs
  refine ⟨_, (hz.app (pb.fst f j)).congr (hzs.mono fun _ h => h.1), z.2.trans ?_⟩
  have e := rep_affine.mp ((hz.app (pb.snd f j)).congr (hzs.mono fun _ h => h.2))
  have hz' : (show _ ⟶ _ from z.1.2) = U.ult A := by ext; exact e _
  exact congrArg j.app hz'

lemma RepExact.of_cover {ι : Type*} {Ys : ι → Space k} (g : ∀ i, Ys i ⟶ X)
    [IsLocalRing A] [IsLocalRing (U.up A)]
    (fp : ∀ i, LocallyFinitePresentation (g i))
    (qc : ∀ i, QuasiCompact (g i))
    (ex : ∀ i, U.RepExact A (Ys i))
    (surj : ∀ x : X (U.up A), ∃ i y, (g i).app y = x)
    (ae : ∀ xs : I → X A, ∃ i, ∀ᶠ j in U.f, ∃ y, (g i).app y = xs j) :
    U.RepExact A X where
  reps x := by
    obtain ⟨i, y, rfl⟩ := surj x
    obtain ⟨_, h⟩ := (ex i).reps y
    exact ⟨_, h.app _⟩
  realize xs := by
    obtain ⟨i, hi⟩ := ae xs
    obtain ⟨ys, hys⟩ := ev_ex hi
    obtain ⟨_, h⟩ := (ex i).realize ys
    exact ⟨_, (h.app _).congr hys⟩
  eq_iff {x x' xs xs'} h h' := by
    obtain ⟨i, y, rfl⟩ := surj x
    obtain ⟨ys, hy, eh⟩ := h.lift (fp i)
    constructor
    · rintro rfl
      obtain ⟨ys', hy', eh'⟩ := h'.lift (fp i)
      filter_upwards [eh, eh', ((ex i).eq_iff hy hy').mp rfl] with j h₁ h₂ h₃
      rw [← h₁, h₃, h₂]
    · intro e
      obtain ⟨y', hy', rfl⟩ := Rep.lift_ae (fp i).representable (qc i) (ys := ys)
        (h'.congr (e.symm.trans (EventuallyEq.symm eh)))
      exact congrArg _ (((ex i).eq_iff hy hy').mpr .rfl)

lemma RepExact.of_etale {ι : Type*} [Finite ι] {Ys : ι → Space k} (hA : VClosed A)
    (g : ∀ i, Ys i ⟶ X) (et : ∀ i, Etale (g i)) (qc : ∀ i, QuasiCompact (g i))
    (cov : ∀ p : X.Pt, ∃ i, p ∈ Set.range (ptMap (g i)))
    (ex : ∀ i, U.RepExact A (Ys i)) :
    U.RepExact A X := by
  have hu : VClosed (U.up A) := hA.ultra U
  have := hA.isLocal
  have := hu.isLocal
  refine of_cover g (fun i => ⟨(et i).representable, ?_⟩) qc ex ?_ ?_
  · intro _ _ _ _ _ sq _ z hz
    exact ((et i).charts sq z hz).finitePresentation
  · intro x
    obtain ⟨i, p, hp⟩ := cov (point x (closedPoint _))
    obtain ⟨y, ey, _⟩ := (et i).lift_vClosed hu x p hp
    exact ⟨_, _, ey⟩
  · intro xs
    by_contra h
    have hh : ∀ᶠ j in U.f, ∀ i, ¬∃ y, (g i).app y = xs j :=
      eventually_all.mpr (fun i => Ultrafilter.eventually_not.mpr fun hi => h ⟨i, hi⟩)
    obtain ⟨j, hj⟩ := hh.exists
    obtain ⟨i, p, hp⟩ := cov (point (xs j) (closedPoint _))
    obtain ⟨y, ey, _⟩ := (et i).lift_vClosed hA (xs j) p hp
    exact hj i ⟨y, ey⟩

end OAI.NumberTheory.Langlands.UFrame
