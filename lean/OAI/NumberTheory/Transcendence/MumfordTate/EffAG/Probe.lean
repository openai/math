module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! # Recognizing open and closed immersions

To test a mono, it suffices to test after pullback along a family of finite
type probes jointly surjective on local points. Indeed, such probes are
locally split by spreading out. And on affine probes it's enough to
illustrate the range by finitely many equations.

Thus we can certify an immersion by finite data and positive tests only.
This lets us bootstrap: to find an atlas effectively we'll need to test
open immersions, so we can't use atlases yet in the test itself.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Transcendence.Effective.ImmTest

variable {X Y : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]

/-- Checking a local-at-target property on jointly local-point-surjective probes. -/
lemma of_probes (P : MorphismProperty Scheme) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) {J : Type*} {U : J → Scheme} (g : ∀ i, U i ⟶ Y)
    [∀ i, LocallyOfFiniteType (g i)]
    (cov : ∀ {A : Type} [CommRing A] [IsLocalRing A] (y : Y.pt A),
      ∃ i, y ∈ Set.range (g i).pt)
    (ok : ∀ i, P (pullback.snd f (g i))) : P f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨i, z, e⟩ := cov (Y.ptOs y)
  obtain ⟨V, hy, a, -, ha⟩ :=
    spread_out_of_isGermInjective' (𝟙 Y) (g i) (x := y) z.hom
      (by rw [Category.comp_id]; exact congrArg Scheme.pt.hom e)
  rw [Category.comp_id] at ha
  have w : (f ⁻¹ᵁ V).ι ≫ f = ((f ∣_ V) ≫ a) ≫ g i := by
    rw [Category.assoc, ha]; exact (isPullback_morphismRestrict f V).flip.w
  refine ⟨V, hy, MorphismProperty.of_isPullback
    (.of_right ?_ (pullback.lift_snd _ _ w) (.of_hasPullback ..)) (ok i)⟩
  rw [pullback.lift_fst, ha]
  exact (isPullback_morphismRestrict f V).flip

/-- Transport a property along equality on local point images, for qc monos. -/
lemma of_same_range (P : MorphismProperty Scheme) [P.RespectsIso]
    (f : X ⟶ Y) {Z : Scheme} (g : Z ⟶ Y)
    [Mono f] [Mono g] [QuasiCompact f] [QuasiCompact g] (hg : P g)
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (y : Y.pt A),
      y ∈ Set.range f.pt ↔ y ∈ Set.range g.pt) :
    P f := by
  obtain ⟨a, ha⟩ := f.lifts_of_localPt g (fun z => (h _).mpr ⟨z, rfl⟩)
  obtain ⟨b, hb⟩ := g.lifts_of_localPt f (fun x => (h _).mp ⟨x, rfl⟩)
  have : IsIso a := ⟨b, by rw [← cancel_mono g]; simp [ha, hb],
    by rw [← cancel_mono f]; simp [ha, hb]⟩
  rw [← P.cancel_left_of_respectsIso a f, ha]
  exact hg

def prop : Bool → MorphismProperty Scheme.{0}
  | false => @IsClosedImmersion
  | true => @IsOpenImmersion

instance (b) : IsZariskiLocalAtTarget (prop b) := by
  cases b <;> unfold prop <;> infer_instance

instance (b) : (prop b).IsStableUnderBaseChange := by
  cases b <;> unfold prop <;> infer_instance

/-- Required ideal value for a point to lift: zero for closed, unit for open. -/
def zeroOrUnit : Bool → Ideal A
  | false => ⊥
  | true => ⊤

open Scheme.IdealSheafData

lemma eval_eq_top_iff [IsLocalRing A] (I : Y.IdealSheafData) (y : Y.pt A) :
    I.eval y = ⊤ ↔ y.support ∉ I.support := by
  rw [← eval_ne_top_iff, not_ne_iff]

lemma iff_ideal [IsLocallyNoetherian Y]
    (b : Bool) (f : X ⟶ Y) [Mono f] [QuasiCompact f] :
    prop b f ↔ ∃ I : Y.IdealSheafData,
      ∀ {A : Type} [CommRing A] [IsLocalRing A] (y : Y.pt A),
        y ∈ Set.range f.pt ↔ I.eval y = zeroOrUnit b := by
  constructor
  · cases b
    · intro (_ : IsClosedImmersion f)
      exact ⟨_, by intro _ _ _ y; exact (eval_ker_eq_bot_iff f y).symm⟩
    · intro (_ : IsOpenImmersion f)
      refine ⟨vanishingIdeal f.opensRange.compl, ?_⟩
      intro _ _ _ y
      rw [Scheme.pt.mem_range_pt_iff, zeroOrUnit, eval_eq_top_iff,
        ← SetLike.mem_coe, coe_support_vanishingIdeal]
      exact not_not.symm
  · rintro ⟨I, h⟩
    cases b
    · exact of_same_range (@IsClosedImmersion) f I.subschemeι inferInstance
        (fun y => (h y).trans (eval_eq_bot_iff_exists I y))
    · refine of_same_range (@IsOpenImmersion) f (Scheme.Opens.ι I.support.compl) inferInstance ?_
      intro _ _ _ y
      rw [h y, zeroOrUnit, eval_eq_top_iff, Scheme.pt.mem_range_pt_iff,
        Scheme.Opens.range_ι]
      rfl

def checkList (L : List R) (φ : R →+* A) : Bool → Prop
  | false => ∀ r ∈ L, φ r = 0
  | true => ∃ r ∈ L, IsUnit (φ r)

lemma map_span_eq_iff [IsLocalRing A] (L : List R) (φ : R →+* A) (b) :
    (Ideal.span {r | r ∈ L}).map φ = zeroOrUnit b ↔ checkList L φ b := by
  cases b
  · rw [zeroOrUnit, ← le_bot_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rfl
  · open IsLocalRing in
      have h (J : Ideal A) : J = ⊤ ↔ ¬ J ≤ maximalIdeal A :=
        not_not.symm.trans (not_iff_not.mpr ⟨le_maximalIdeal,
          ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top⟩)
    rw [zeroOrUnit, h, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.not_subset]
    simp [checkList]

lemma exists_sp_ideal [IsNoetherianRing R] (I : (Sp R).IdealSheafData) :
    ∃ L : List R, Sp.ideal (Ideal.span {r | r ∈ L}) = I := by
  obtain ⟨J, rfl⟩ := Sp.ideal_surjective I
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  refine ⟨s.toList, ?_⟩
  rw [show {r | r ∈ s.toList} = (s : Set R) by ext; simp]
  exact congrArg _ hs

lemma iff_list [IsNoetherianRing R] (b : Bool) (f : X ⟶ Sp R)
    [Mono f] [QuasiCompact f] :
    prop b f ↔ ∃ L : List R,
      ∀ {A : Type} [CommRing A] [IsLocalRing A] (y : (Sp R).pt A),
        y ∈ Set.range f.pt ↔ checkList L y.toRingHom b := by
  rw [iff_ideal, Function.Surjective.exists (exists_sp_ideal (R := R))]
  refine exists_congr fun _ => forall_congr' fun A => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun y => ?_
  rw [Sp.eval_ideal, map_span_eq_iff]

variable {D E : SchFT R} (b : Bool) (f : D ⟶ E)

lemma range_iff {s : (Sp R).pt A} (y : E.pt s) :
    y.val ∈ Set.range f.hom.pt ↔ ∃ x, f.pt x = y := by
  constructor
  · rintro ⟨x, h⟩
    refine ⟨⟨x, ?_⟩, Subtype.ext h⟩
    rw [← f.pt_over, h, y.property]
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

lemma mono_iff :
    Mono f.hom ↔
      ∀ {A : Type} [CommRing A] [IsLocalRing A] (s : (Sp R).pt A) (x y : D.pt s),
        f.pt x = f.pt y → x = y := by
  refine ⟨fun _ _ _ _ _ _ _ h => Subtype.ext (f.hom.pt_injective (congrArg Subtype.val h)),
    fun h => f.hom.mono_of_localPt ?_⟩
  intro _ _ _
  exact f.injective_pt_of_fiberwise (fun s _ _ => h s _ _)

lemma pb_range {P : AP R} (g : P.obj ⟶ E) {s : (Sp R).pt A} (y : P.obj.pt s) :
    y.val ∈ Set.range (pullback.snd f.hom g.hom).pt ↔ ∃ x, f.pt x = g.pt y := by
  rw [← range_iff]
  have H := IsPullback.of_hasPullback f.hom g.hom
  constructor
  · rintro ⟨z, h⟩
    rw [SFT.pt_val, ← h]
    exact ⟨_, H.pt_comm z⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, H.ptLift_snd x y.val hx⟩

def Covered {n} {P : Fin n → AP R} (g : ∀ i, (P i).obj ⟶ E) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] (s : (Sp R).pt A) (y : E.pt s),
    ∃ i x, (g i).pt x = y

def CutOut {P : AP R} (g : P.obj ⟶ E) : Prop :=
  ∃ L : List P.eqns.Ring,
    ∀ {A : Type} [CommRing A] [IsLocalRing A] (s : (Sp R).pt A)
        (y : P.obj.pt s), (∃ x, f.pt x = g.pt y) ↔ checkList L (P.hom y.val) b

variable [IsNoetherianRing R]

lemma cutOut_iff [Mono f.hom] {P : AP R} (g : P.obj ⟶ E) :
    CutOut b f g ↔ prop b (pullback.snd f.hom g.hom) := by
  rw [iff_list b (pullback.snd f.hom g.hom)]
  refine exists_congr fun L => ⟨fun h A _ _ y =>
    (pb_range f g ⟨y, rfl⟩).trans (h _ _), fun h A _ _ s y =>
      (pb_range f g y).symm.trans (h _)⟩

/-- The immersion criterion in terms of positive tests on finite data. -/
lemma criterion :
    prop b f.hom ↔ Mono f.hom ∧
      ∃ (n : ℕ) (P : Fin n → AP R) (g : ∀ i, (P i).obj ⟶ E),
        Covered g ∧ ∀ i, CutOut b f (g i) := by
  constructor
  · intro h
    have : Mono f.hom := by
      cases b <;> unfold prop at h <;> infer_instance
    obtain ⟨a⟩ := (inferInstance : Nonempty (AGAtlas E))
    refine ⟨this, _, _, fun i => (a.chart i).f, ?_, fun i =>
      (cutOut_iff ..).mpr (MorphismProperty.pullback_snd _ _ h)⟩
    intro _ _ _ s y
    obtain ⟨i, hi⟩ := a.cover_pt y.val
    exact ⟨i, (range_iff _ y).mp hi⟩
  · rintro ⟨h, _, _, g, cov, ok⟩
    refine of_probes (prop b) f.hom (fun i => (g i).hom) ?_
      (fun i => (cutOut_iff ..).mp (ok i))
    intro _ _ _ y
    obtain ⟨i, hi⟩ := cov _ ⟨y, rfl⟩
    exact ⟨i, (range_iff _ _).mpr hi⟩

end OAI.NumberTheory.Transcendence.Effective.ImmTest
