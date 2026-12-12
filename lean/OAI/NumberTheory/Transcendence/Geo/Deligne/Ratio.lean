module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction

/-! # Two-generator blowup used for rh detection -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Scheme Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.Deligne

open Tracker

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]

private def adMap (A : Subalgebra R F) (x : F) : A →+* ad A x :=
  (Subalgebra.inclusion (le_sup_left : A ≤ ad A x)).toRingHom


private lemma isBlowup_ad (A : Subalgebra R F) (x : F)
    (a b : A) (ha : a ≠ 0) (e : a.val * x = b.val) :
    IsBlowupRing (Ideal.span {a, b}) a (adMap A x) := by
  let f := adMap A x
  have inj : Function.Injective f := Subalgebra.inclusion_injective (le_sup_left : A ≤ ad A x)
  have h : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  let x' : ad A x := ⟨x, (le_sup_right : Algebra.adjoin R {x} ≤ ad A x)
    (Algebra.subset_adjoin rfl)⟩
  have e' : f a * x' = f b := Subtype.ext e
  refine ⟨h, mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff f inj).mpr ha), ?_, ?_, ?_⟩
  · have hh : Ideal.span {a, b} ≤ (Ideal.span {f a}).comap f := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_singleton _)
      · exact Ideal.mem_span_singleton.mpr ⟨x', e'.symm⟩
    exact fun _ hr => Ideal.mem_span_singleton.mp (hh hr)
  · intro r hr
    have : r = 0 := inj (hr.trans (map_zero f).symm)
    exact ⟨0, by rw [this, mul_zero]⟩
  intro T g
  have gA (r : A) : f r ∈ T :=
    g (a * r) (Ideal.mul_mem_right _ _ h) _ (map_mul f a r).symm
  have gx : x' ∈ T := g b (Ideal.subset_span (by simp)) _ e'
  let P : Subalgebra R F := {
    T.map (ad A x).val with
    algebraMap_mem' r := ⟨_, gA (algebraMap R A r), rfl⟩ }
  have incl : ad A x ≤ P := sup_le
    (fun z hz => ⟨_, gA ⟨z, hz⟩, rfl⟩)
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨x', gx, rfl⟩))
  refine top_le_iff.mp fun y _ => ?_
  obtain ⟨t, ht, hy⟩ := incl y.property
  exact (show t = y from Subtype.ext hy) ▸ ht

set_option backward.isDefEq.respectTransparency false in
/-- A blowup is bijective on field points away from a closed subscheme
containing the center. -/
lemma blowup_excision {I : Ideal R} {Y : Scheme} {p : Y ⟶ Sp R}
    (hp : (Sp.ideal I).IsBlowup p) (J : Ideal R) (h : J ≤ I) :
    ExcisionOnPoints (Sp.map (Ideal.Quotient.mk J)) p := by
  intro K _ x hx
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective x
  change Sp.pt f ∉ _ at hx
  change ∃! y, p.pt y = Sp.pt f
  have hf : I.map f = ⊤ := by
    by_contra e
    have hJ : J ≤ RingHom.ker f := h.trans <| (Ideal.map_eq_bot_iff_le_ker f).mp
      ((eq_bot_or_eq_top _).resolve_right e)
    exact hx ⟨Sp.pt (Ideal.Quotient.lift J f (fun _ h => hJ h)), by
      simp [Ideal.Quotient.lift_comp_mk]⟩
  have c : ((Sp.ideal I).comap (Sp.map f)).IsCartier := by
    rw [Sp.comap_ideal, hf, show Sp.ideal (⊤ : Ideal K) = ⊤ from map_top Sp.ideal.toOrderIso]
    exact isCartier_top
  exact ⟨⟨hp.lift _ c⟩, pt.ext (hp.lift_fac _ c),
    fun y hy => pt.ext (hp.unique c (show y.hom ≫ p = Sp.map f from congrArg pt.hom hy) (hp.lift_fac _ c))⟩

private lemma chart_exc {Y : Scheme} {p : Y ⟶ Sp R}
    {a b : R} {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T}
    (hp : (Sp.ideal (Ideal.span {a, b})).IsBlowup p)
    (ha : IsBlowupRing (Ideal.span {a, b}) a f)
    (hb : IsBlowupRing (Ideal.span {a, b}) b g) :
    IsOpenExcision (hp.chartSpec ha) (hp.chartSpec hb) := by
  apply IsOpenExcision.of_or
  intro y
  rw [hp.range_chartSpec ha, hp.range_chartSpec hb]
  let s : Bool → R := fun t => if t then a else b
  have e : Set.range s = {a, b} := by
    ext; simp [s, eq_comm, or_comm]
  obtain ⟨i, hi⟩ := (hp.stdChart_isOpenCover s (by rw [e])).exists_mem y
  cases i
  · exact Or.inr hi
  · exact Or.inl hi

private lemma chart_comm {A : Subalgebra R F}
    {x : F} {a : A} {I : Ideal A} {Y : Scheme} {p : Y ⟶ Sp A}
    (hp : (Sp.ideal I).IsBlowup p) (ha : IsBlowupRing I a (adMap A x)) :
    hp.chartSpec ha ≫ p ≫ Tracker.π A = Tracker.π (ad A x) := by
  rw [hp.chartSpec_fac_assoc, Tracker.π, ← Sp.map_comp]
  rfl

theorem RatioBlowup.of_proper
    (proper : ∀ {X Y : Scheme.{0}} (I : X.IdealSheafData) (p : Y ⟶ X),
      I.FG → I.IsBlowup p → IsProper p) : RatioBlowup where
  model {R F} _ _ _ _ _ _ A _ x hx := by
    obtain ⟨⟨t, r⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) x
    let a := algebraMap R A (r : R)
    let b := algebraMap R A t
    have na : a.val ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (nonZeroDivisors.coe_ne_zero r)
    have E : a.val * x = b.val := (mul_comm _ _).trans e
    have nb : b.val ≠ 0 := E ▸ mul_ne_zero na hx
    obtain ⟨Y, p, hp⟩ := exists_isBlowup (Sp.ideal (Ideal.span {a, b}))
    have ha := isBlowup_ad A x a b (fun h => na (congrArg Subtype.val h)) E
    have hb := isBlowup_ad A x⁻¹ b a (fun h => nb (congrArg Subtype.val h))
      (by rw [← E, mul_inv_cancel_right₀ hx])
    rw [Set.pair_comm b a] at hb
    refine ⟨r, Y, p, _, _, nonZeroDivisors.coe_ne_zero r,
      ⟨.spec_of_surjective _ Ideal.Quotient.mk_surjective, proper _ p ?_ hp,
        blowup_excision hp (Ideal.span {a}) (Ideal.span_mono ?_)⟩,
      chart_exc hp ha hb, chart_comm hp ha, chart_comm hp hb⟩
    · exact (Sp.fg_ideal _).mpr (Submodule.fg_span (Set.toFinite _))
    · simp

end OAI.NumberTheory.Transcendence.Deligne
