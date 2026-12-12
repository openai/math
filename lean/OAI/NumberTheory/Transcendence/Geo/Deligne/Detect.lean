module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Valuations detect rh-separated presheaves

We track where some nonzero section over X stays nonzero (`Bad`). Assume
at least one side of an excision pair retains nonzeroness. Then there is
a point of X, valued in a valuation ring, such that the given section
stays nonzero in every neighbourhood.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {X Y Z : Scheme.{0}}

structure Tracker (X : Scheme.{0}) where
  Bad {Y : Scheme.{0}} (f : Y ⟶ X) : Prop
  start : Bad (𝟙 X)
  sft {Y : Scheme.{0}} (f : Y ⟶ X) : Bad f → IsSFT f
  of_comp {Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) [IsSFT g] :
    Bad (f ≫ g) → Bad g
  ne {Y : Scheme.{0}} (f : Y ⟶ X) : Bad f → Nonempty Y
  fork {Y Z Z' : Scheme.{0}} (f : Y ⟶ X) (i : Z ⟶ Y) (p : Z' ⟶ Y)
    [IsSFT i] [IsSFT p] : IsMVExcision i p → Bad f → Bad (i ≫ f) ∨ Bad (p ≫ f)

namespace Tracker

variable (t : Tracker X)

lemma side (i : Y ⟶ X) (p : Z ⟶ X) [IsSFT i] [IsSFT p] (h : IsMVExcision i p) :
    t.Bad i ∨ t.Bad p := by
  simpa using t.fork (𝟙 X) i p h t.start

def move {f : Y ⟶ X} (hf : t.Bad f) : Tracker Y where
  Bad g := t.Bad (g ≫ f)
  start := by simpa
  sft g hg := by
    have := t.sft f hf
    have := t.sft (g ≫ f) hg
    exact IsSFT.of_comp g f
  of_comp a b _ h := by
    have := t.sft f hf
    exact t.of_comp a _ (by simpa using h)
  ne g := t.ne _
  fork g i p _ _ h e := by simpa using t.fork _ i p h e

def Detected : Prop :=
  ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (x : Sp V ⟶ X),
    ∀ ⦃Y⦄ (f : Y ⟶ X) [IsSFT f] (y : Sp V ⟶ Y), y ≫ f = x → t.Bad f

lemma detected_move {f : Y ⟶ X} (hf : t.Bad f) (h : (t.move hf).Detected) :
    t.Detected := by
  obtain ⟨V, r, d, v, x, hx⟩ := h
  refine ⟨V, r, d, v, x ≫ f, ?_⟩
  intro Z g _ y e
  apply t.of_comp (pullback.fst g f)
  rw [pullback.condition]
  exact hx (pullback.snd g f) (pullback.lift y x e) (pullback.lift_snd ..)

lemma bad_iso (f : Y ⟶ X) [IsIso f] : t.Bad f := by
  have : IsSFT f := {}
  apply t.of_comp (inv f) f
  rw [IsIso.inv_hom_id]
  exact t.start

/-! ## Reduction to the generic affine case -/

section Affine

variable {R : Type} [CommRing R]

local instance qclosed (I : Ideal R) : IsClosedImmersion (Sp.map (Ideal.Quotient.mk I)) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

local instance qsft (I : Ideal R) : IsSFT (Sp.map (Ideal.Quotient.mk I)) where

def Generic (t : Tracker (Sp R)) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] (f : R →+* B), t.Bad (Sp.map f) → Function.Injective f

/-- Pass to an ideal maximal among kernels. -/
lemma exists_generic [IsNoetherianRing R] (t : Tracker (Sp R)) :
    ∃ (I : Ideal R) (h : t.Bad (Sp.map (Ideal.Quotient.mk I))), (t.move h).Generic := by
  let S := {I : Ideal R | ∃ (B : Type) (_ : CommRing B) (f : R →+* B),
    t.Bad (Sp.map f) ∧ RingHom.ker f = I}
  have h : S.Nonempty :=
    ⟨_, R, inferInstance, RingHom.id R, by rw [Sp.map_id]; exact t.start, rfl⟩
  obtain ⟨I, ⟨B, r, f, hf, e⟩, m⟩ := wellFounded_gt.has_min S h
  have H : t.Bad (Sp.map (Ideal.Quotient.mk I)) := by
    apply t.of_comp (Sp.map (Ideal.Quotient.lift I f (by rw [← e]; intros; assumption)))
    rw [← Sp.map_comp, Ideal.Quotient.lift_comp_mk]
    exact hf
  refine ⟨I, H, ?_⟩
  intro C c g hg
  let J := RingHom.ker (g.comp (Ideal.Quotient.mk I))
  have hIJ : I ≤ J := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hJI : J ≤ I := by
    by_contra h'
    exact m J ⟨C, c, _, by rw [Sp.map_comp]; exact hg, rfl⟩ (lt_of_le_not_ge hIJ h')
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJI hx)

lemma Generic.isDomain {t : Tracker (Sp R)} (h : t.Generic) : IsDomain R := by
  have : Nontrivial R := PrimeSpectrum.nontrivial (t.ne _ t.start).some
  suffices NoZeroDivisors R from NoZeroDivisors.to_isDomain _
  constructor
  intro a b hab
  let I (r : R) := Ideal.span {r}
  let q (r : R) := Sp.map (Ideal.Quotient.mk (I r))
  suffices hh : ExcisionOnPoints (q a) (q b) by
    have hz (r : R) (hr : t.Bad (q r)) : r = 0 := by
      apply h (Ideal.Quotient.mk (I r)) hr
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    exact (t.side (q a) (q b) (.inl ⟨inferInstance, inferInstance, hh⟩)).imp (hz a) (hz b)
  intro K _ x hx
  have lift (r : R) (hr : x.toRingHom r = 0) : x ∈ Set.range (q r).pt := by
    have hh : I r ≤ RingHom.ker x.toRingHom := by simp [I, Ideal.span_le, hr]
    exact ⟨Sp.pt (Ideal.Quotient.lift (I r) x.toRingHom (fun _ h => hh h)),
      by
        change (Sp.map (Ideal.Quotient.mk (I r))).pt _ = x
        erw [Sp.map_pt, Sp.toRingHom_pt, Ideal.Quotient.lift_comp_mk]
        exact Sp.pt_toRingHom x⟩
  have he : x.toRingHom a * x.toRingHom b = 0 := by rw [← map_mul, hab, map_zero]
  obtain ha | hb := mul_eq_zero.mp he
  · exact (hx (lift a ha)).elim
  · obtain ⟨y, hy⟩ := lift b hb
    exact ⟨y, hy, fun z hz => Scheme.pt.ext ((cancel_mono (q b)).mp
      (congrArg Scheme.pt.hom (hz.trans hy.symm)))⟩

end Affine

section Pro

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]

private lemma extract {A : Subalgebra R F} (h : A.FG)
    {ι : Type} [Nonempty ι] {B : ι → Subalgebra R F} (dir : Directed (· ≤ ·) B)
    (hab : A ≤ ⨆ i, B i) : ∃ i, A ≤ B i := by
  obtain ⟨s, rfl⟩ := h
  rw [Algebra.adjoin_le_iff, Subalgebra.coe_iSup_of_directed dir] at hab
  choose j hj using fun x : s => Set.mem_iUnion.mp (hab x.property)
  obtain ⟨i, hi⟩ := dir.finite_le j
  exact ⟨i, Algebra.adjoin_le_iff.mpr (fun x hx => hi ⟨x, hx⟩ (hj _))⟩

private lemma fg_single (R : Type) [CommRing R] [Algebra R F] (x : F) :
    (Algebra.adjoin R {x}).FG := ⟨{x}, by simp⟩

def ad (A : Subalgebra R F) (x : F) : Subalgebra R F :=
  A ⊔ Algebra.adjoin R {x}

private lemma extract_ad {A B : Subalgebra R F} {x : F}
    (h : B.FG) (hBA : B ≤ ad A x) :
    ∃ C : Subalgebra R F, C.FG ∧ C ≤ A ∧ B ≤ ad C x := by
  let I := {C : Subalgebra R F // C.FG ∧ C ≤ A}
  have : Nonempty I := ⟨⊥, Subalgebra.fg_bot, bot_le⟩
  have dir : Directed (· ≤ ·) (fun i : I => ad i.val x) := fun i j =>
    ⟨⟨_, i.property.1.sup j.property.1, sup_le i.property.2 j.property.2⟩,
      sup_le_sup le_sup_left le_rfl, sup_le_sup le_sup_right le_rfl⟩
  have eq : A ≤ ⨆ i : I, i.val := by
    intro a ha
    let i : I := ⟨_, fg_single R a,
      Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha)⟩
    exact (le_iSup (fun i : I => i.val) i) (Algebra.subset_adjoin (Set.mem_singleton _))
  obtain ⟨i, hi⟩ := extract h dir (by
    apply le_trans hBA
    unfold ad
    rw [← iSup_sup]
    exact sup_le_sup eq le_rfl)
  exact ⟨_, i.property.1, i.property.2, hi⟩

/-- If badness of finite type subalgebras persists in at least one of
the two ratio extensions, get a bad pro-system with valuation ring union. -/
private lemma zorn_bad (P : Subalgebra R F → Prop) (start : P ⊥)
    (mono : ∀ ⦃A B : Subalgebra R F⦄, A.FG → A ≤ B → P B → P A)
    (div : ∀ (A : Subalgebra R F), A.FG → P A → ∀ x : F, x ≠ 0 →
      P (ad A x) ∨ P (ad A x⁻¹)) :
    ∃ A : Subalgebra R F, ValuationRing A ∧
      ∀ B : Subalgebra R F, B.FG → B ≤ A → P B := by
  let S := {A | ∀ B : Subalgebra R F, B.FG → B ≤ A → P B}
  have chain (c) (hc : c ⊆ S) (dir : IsChain (· ≤ ·) c) (y) (hy : y ∈ c) :
      ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    refine ⟨⨆ z : c, z.val, ?_, fun z hz => le_iSup (fun z : c => z.val) ⟨z, hz⟩⟩
    intro B hB h
    obtain ⟨i, hi⟩ := extract hB (directedOn_iff_directed.mp dir.directedOn) h
    exact hc i.property B hB hi
  obtain ⟨A, -, hA, m⟩ := zorn_le_nonempty₀ S chain ⊥ (fun _ fg le => mono fg le start)
  suffices h : ∀ x, x ∈ A ∨ x⁻¹ ∈ A by
    let V : ValuationSubring F := ⟨A.toSubring, h⟩
    exact ⟨A, inferInstanceAs (ValuationRing V), hA⟩
  have fail (x : F) (hx : x ∉ A) :
      ∃ C : Subalgebra R F, C.FG ∧ C ≤ A ∧ ¬ P (ad C x) := by
    by_contra! h
    have s : ad A x ∈ S := by
      intro B fg le
      obtain ⟨C, fg', le', k⟩ := extract_ad fg le
      exact mono fg k (h C fg' le')
    have := Algebra.adjoin_le_iff.mp (le_sup_right.trans (m s le_sup_left))
    exact hx (this (Set.mem_singleton _))
  intro x
  by_contra! h
  obtain ⟨B, fB, lB, nB⟩ := fail x h.1
  obtain ⟨C, fC, lC, nC⟩ := fail x⁻¹ h.2
  have ne : x ≠ 0 := by rintro rfl; exact h.1 (zero_mem _)
  rcases div _ (fB.sup fC) (hA _ (fB.sup fC) (sup_le lB lC)) x ne with k | k
  · exact nB (mono (fB.sup (fg_single R _)) (sup_le_sup le_sup_left le_rfl) k)
  · exact nC (mono (fC.sup (fg_single R _)) (sup_le_sup le_sup_right le_rfl) k)

def π (A : Subalgebra R F) : Sp A ⟶ Sp R := Sp.map (algebraMap R A)

lemma π_sft (A : Subalgebra R F) (fg : A.FG) : IsSFT (π A) := by
  have : LocallyOfFiniteType (π A) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (A.fg_iff_finiteType.mp fg))
  exact {}

def q (A : Subalgebra R F) (r : R) :=
  Ideal.Quotient.mk (Ideal.span {algebraMap R A r})

end Pro

end Tracker

open Tracker

/-- The two-chart blowup needed in valuation detection (target lemma). -/
class RatioBlowup : Prop where
  model {R F : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (A : Subalgebra R F) (fg : A.FG) (x : F) (hx : x ≠ 0) :
    ∃ (r : R) (Y : Scheme) (p : Y ⟶ Sp A)
       (u : Sp (ad A x) ⟶ Y) (v : Sp (ad A x⁻¹) ⟶ Y),
      r ≠ 0 ∧ IsProperExcision (Sp.map (q A r)) p ∧ IsOpenExcision u v ∧
      u ≫ p ≫ π A = π (ad A x) ∧ v ≫ p ≫ π A = π (ad A x⁻¹)

namespace Tracker

variable {R F : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]

lemma generic_div [RatioBlowup]
    {t : Tracker (Sp R)} (gen : t.Generic)
    (A : Subalgebra R F) (fg : A.FG) (h : t.Bad (π A)) (x : F) (hx : x ≠ 0) :
    t.Bad (π (ad A x)) ∨ t.Bad (π (ad A x⁻¹)) := by
  obtain ⟨r, Y, p, u, v, hr, he, ho, hu, hv⟩ := RatioBlowup.model A fg x hx
  have : IsProper p := he.proper
  have : IsSFT p := {}
  have : IsClosedImmersion (Sp.map (q A r)) := he.closed
  have : IsSFT (Sp.map (q A r)) := {}
  have : IsSFT (π A) := t.sft _ h
  rcases t.fork (π A) _ _ (.inl he) h with hz | hp
  · rw [π, ← Sp.map_comp] at hz
    exact (hr (gen _ hz (by
      rw [map_zero, RingHom.comp_apply, q, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl))).elim
  · have : IsSFT u :=
      have : IsSFT (u ≫ p ≫ π A) := by rw [hu]; exact π_sft _ (fg.sup (fg_single ..))
      IsSFT.of_comp _ (p ≫ π A)
    have : IsSFT v :=
      have : IsSFT (v ≫ p ≫ π A) := by rw [hv]; exact π_sft _ (fg.sup (fg_single ..))
      IsSFT.of_comp _ (p ≫ π A)
    rw [← hu, ← hv]
    exact t.fork _ _ _ (.inr ho) hp

omit [IsDomain R] [IsNoetherianRing R] [IsFractionRing R F] in
private lemma bad_affine (t : Tracker (Sp R)) (V : Subalgebra R F)
    (hV : ∀ A : Subalgebra R F, A.FG → A ≤ V → t.Bad (π A))
    {B : Type} [CommRing B] (f : Sp B ⟶ Sp R) [IsSFT f]
    (y : Sp V ⟶ Sp B) (e : y ≫ f = π V) : t.Bad f := by
  obtain ⟨g, rfl⟩ : ∃ g, Sp.map g = f := ⟨_, Sp.map_pre f⟩
  obtain ⟨y, rfl⟩ : ∃ h, Sp.map h = y := ⟨_, Sp.map_pre y⟩
  rw [π, ← Sp.map_comp] at e
  have hh : y.comp g = algebraMap R V := by simpa using congrArg Sp.pre e
  let := g.toAlgebra
  have : g.FiniteType :=
    HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Sp.map g))
  have : Algebra.FiniteType R B := this
  let l : B →ₐ[R] V := { y with commutes' := fun r => DFunLike.congr_fun hh r }
  let m := V.val.comp l
  let A := (⊤ : Subalgebra R B).map m
  have mem (x) : m x ∈ A := ⟨x, trivial, rfl⟩
  apply t.of_comp (Sp.map ((m.codRestrict A mem) : B →+* A))
  rw [← Sp.map_comp, show g = algebraMap R B by rfl, AlgHom.comp_algebraMap]
  apply hV A (Algebra.FiniteType.out.map m)
  rintro _ ⟨x, -, rfl⟩
  exact (l x).property

omit [IsFractionRing R F] [IsDomain R] in
private lemma detected_of_val (t : Tracker (Sp R)) (V : Subalgebra R F) [ValuationRing V]
    (hV : ∀ A : Subalgebra R F, A.FG → A ≤ V → t.Bad (π A)) : t.Detected := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, π V, ?_⟩
  intro Y f _ y e
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hy := Y.affineCover.covers (y (IsLocalRing.closedPoint V))
  let i := Y.affineCover.idx (y (IsLocalRing.closedPoint V))
  let g := Y.affineCover.f i
  have : IsSFT g := {}
  have hr : Set.range y ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    exact (IsLocalRing.specializes_closedPoint x).mem_open
      (y ⁻¹ᵁ g.opensRange).isOpen hy
  apply t.of_comp g
  have hs : IsSFT (g ≫ f) := inferInstance
  have hh : IsOpenImmersion.lift g y hr ≫ g ≫ f = π V := by
    rw [IsOpenImmersion.lift_fac_assoc]; exact e
  exact @bad_affine _ _ _ _ _ t V hV _ _ (g ≫ f) hs _ hh

lemma detected_generic [RatioBlowup] (t : Tracker (Sp R)) (gen : t.Generic) :
    t.Detected := by
  obtain ⟨V, v, hV⟩ := zorn_bad (fun A : Subalgebra R (FractionRing R) => t.Bad (π A))
    (by
      let A : Subalgebra R (FractionRing R) := ⊥
      have : IsIso (CommRingCat.ofHom (algebraMap R A)) := by
        rw [ConcreteCategory.isIso_iff_bijective]
        exact ⟨fun _ _ h => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val h),
          fun y => (Algebra.mem_bot.mp y.property).imp fun _ => Subtype.ext⟩
      have : IsIso (π A) := by unfold π Sp.map; infer_instance
      exact t.bad_iso (π A))
    (by
      intro A B fg le h
      have := π_sft _ fg
      apply t.of_comp (Sp.map (Subalgebra.inclusion le : A →+* B))
      rw [π, ← Sp.map_comp, AlgHom.comp_algebraMap]; exact h)
    (generic_div gen)
  exact detected_of_val t V hV

end Tracker


theorem _root_.AlgebraicGeometry.IsOpenExcision.of_or (i : Z ⟶ X) (f : Y ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion f]
    (h : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range f) : IsOpenExcision i f where
  left := inferInstance
  right := inferInstance
  lifts {K} _ x hx := by
    let P := x.hom (IsLocalRing.closedPoint K)
    have lift {T : Scheme} (g : T ⟶ X) [IsOpenImmersion g] (hg : P ∈ Set.range g) :
        x ∈ Set.range g.pt := by
      have hs : Set.range x.hom ⊆ Set.range g := by
        rintro _ ⟨z, rfl⟩
        exact (IsLocalRing.specializes_closedPoint z).mem_open
          (x.hom ⁻¹ᵁ g.opensRange).isOpen hg
      exact ⟨⟨IsOpenImmersion.lift g x.hom hs⟩, Scheme.pt.ext (IsOpenImmersion.lift_fac ..)⟩
    obtain ⟨y, hy⟩ := lift f ((h P).resolve_left (mt (lift i) hx))
    exact ⟨y, hy, fun z hz => Scheme.pt.ext ((cancel_mono f).mp
      (congrArg Scheme.pt.hom (hz.trans hy.symm)))⟩

theorem _root_.AlgebraicGeometry.IsOpenExcision.union (U V : X.Opens) :
    IsOpenExcision (X.homOfLE (le_sup_left : U ≤ U ⊔ V)) (X.homOfLE le_sup_right) := by
  apply IsOpenExcision.of_or
  rintro ⟨x, hx⟩
  change x ∈ U ∨ x ∈ V at hx
  rcases hx with a | a
  · exact Or.inl ⟨⟨x, a⟩, Subtype.ext (Scheme.homOfLE_apply ..)⟩
  · exact Or.inr ⟨⟨x, a⟩, Subtype.ext (Scheme.homOfLE_apply ..)⟩

namespace Tracker

variable [AlgebraicGeometry.IsNoetherian X]

lemma bad_affine_open (t : Tracker X) :
    ∃ U : X.affineOpens, t.Bad U.val.ι := by
  suffices h : t.Bad (⊤ : X.Opens).ι → ∃ U : X.affineOpens, t.Bad U.val.ι from
    h (t.bad_iso X.topIso.hom)
  refine compact_open_induction_on (P := fun V => t.Bad V.ι → _) ⊤ isCompact_univ ?_ ?_
  · intro h
    exact (t.ne _ h).some.property.elim
  · intro V _ U ih h
    have (V W : X.Opens) (h : V ≤ W) : IsSFT (X.homOfLE h) := {}
    rcases t.fork _ _ _ (.inr (.union V U.1)) h with k | k
    · exact ih (by simpa using k)
    · exact ⟨U, by simpa using k⟩

lemma detected_sp [RatioBlowup] {R : Type} [CommRing R] [IsNoetherianRing R]
    (t : Tracker (Sp R)) : t.Detected := by
  obtain ⟨I, h, g⟩ := t.exists_generic
  have := g.isDomain
  exact t.detected_move h (detected_generic _ g)

/-- Detection on a valuation ring. -/
theorem detected [RatioBlowup] (t : Tracker X) : t.Detected := by
  obtain ⟨U, h⟩ := t.bad_affine_open
  have := IsLocallyNoetherian.component_noetherian U
  exact t.detected_move h
    ((t.move h).detected_move ((t.move h).bad_iso U.property.isoSpec.inv)
      (detected_sp (R := Γ(X, U)) _))

end Tracker

end OAI.NumberTheory.Transcendence.Deligne
