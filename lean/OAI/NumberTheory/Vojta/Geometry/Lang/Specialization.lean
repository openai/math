module

public import OAI.NumberTheory.Vojta.Geometry.Lang.Nondensity
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
public import OAI.NumberTheory.Vojta.Geometry.Marking.TotalSpace
import Mathlib.AlgebraicGeometry.SpreadingOut
import OAI.NumberTheory.Vojta.Geometry.Lang.ClosedPoint
import OAI.NumberTheory.Vojta.Geometry.Lang.HighDegreePoints
import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralLifts
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension

/-!
# Theorem C: specialization

Pass from the variety over the function field to the marked total
space over the curve; points become sections. One dense open on the
base suffices to control boundary avoidance and admissibility of
specializations, via spreading out.

Choose a sufficiently high-degree closed point in that open: by
`one_point` evaluation there is injective on these sections and lands
outside the exceptional set. Applying the induction hypothesis to
the fibre gives finiteness.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

/-! ### Enlarging rings -/

variable {K : Type} [Field K] {A : Type} [CommRing A]

public lemma finite_subalg (A K : Type) [CommRing A] [Field K] [Algebra A K]
    [Algebra.EssFiniteType A K] :
    ∃ R : Subalgebra A K, Algebra.FiniteType A R ∧ IsFractionRing R K := by
  let R := Algebra.EssFiniteType.subalgebra A K
  have eq : Algebra.EssFiniteType.submonoid A K = nonZeroDivisors R := by
    ext x
    rw [mem_nonZeroDivisors_iff_ne_zero]
    change IsUnit (x : K) ↔ _
    rw [isUnit_iff_ne_zero]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  refine ⟨R, inferInstance, ?_⟩
  change IsLocalization (nonZeroDivisors R) K
  rw [← eq]
  infer_instance

variable [Algebra.FiniteType ℤ A]

private lemma ring_factor [Algebra.EssFiniteType ℤ K] (a : Sp K ⟶ Sp A) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K) (b : Sp R ⟶ Sp A),
      Sp.map (algebraMap R K) ≫ b = a := by
  let : Algebra A K := (Spec.preimage a).hom.toAlgebra
  have := Algebra.EssFiniteType.of_comp ℤ A K
  obtain ⟨R, ft, frac⟩ := finite_subalg A K
  refine ⟨R, inferInstance, Algebra.FiniteType.trans ‹_› ft, inferInstance,
    frac, Sp.map (algebraMap A R), ?_⟩
  rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  exact Spec.map_preimage a

variable {X M F : Scheme.{0}}

private lemma admissible_of_diagram [Algebra.EssFiniteType ℤ K]
    {p : X ⟶ Sp K} {D : Set X} {P : Set (Sp K ⟶ X)}
    (rat : ∀ x ∈ P, x ≫ p = 𝟙 _)
    {a : Sp K ⟶ Sp A} {m : M ⟶ Sp A} [LocallyOfFiniteType m] [QuasiCompact m]
    {i : F ⟶ M} {v : F ⟶ X} (sq : IsPullback i (v ≫ p) m a)
    (avoid : ∀ z, v z ∉ D)
    (lift : ∀ x ∈ P, ∃ (s : Sp A ⟶ M) (y : Sp K ⟶ F),
      s ≫ m = 𝟙 _ ∧ y ≫ i = a ≫ s ∧ y ≫ v = x) :
    Admissible p D P := by
  obtain ⟨R, _, _, _, _, b, rfl⟩ := ring_factor a
  let c := Sp.map (algebraMap R K)
  let i' := pullback.lift i ((v ≫ p) ≫ c)
    (f := m) (g := b) (by rw [Category.assoc, sq.w])
  have i₁ : i' ≫ pullback.fst m b = i := pullback.lift_fst ..
  have i₂ : i' ≫ pullback.snd m b = (v ≫ p) ≫ c := pullback.lift_snd ..
  refine ⟨rat, .inr ⟨R, ‹_›, ‹_›, ‹_›, ‹_›, _, pullback.snd m b, inferInstance,
    inferInstance, F, i', v, .of_right (by rw [i₁]; exact sq) i₂ (.of_hasPullback ..),
    avoid, ?_⟩⟩
  intro x hx
  obtain ⟨s, y, sm, yi, yv⟩ := lift x hx
  refine ⟨pullback.lift (b ≫ s) (𝟙 _) (by rw [Category.assoc, sm,
      Category.comp_id, Category.id_comp]),
    y, pullback.lift_snd .., ?_, yv⟩
  apply pullback.hom_ext
  · rw [Category.assoc, i₁, Category.assoc, pullback.lift_fst, yi, Category.assoc]
  · rw [Category.assoc, i₂, ← Category.assoc, ← Category.assoc,
      yv, rat x hx, Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id]

/-! ### Controlling specializations -/

variable {C Z : Scheme.{0}}

/-- On a given open, the sections avoid B and yield admissible points in fibres. -/
private structure Control (π : Z ⟶ C) (B : Set Z) (H : Set (C ⟶ Z)) (U : C.Opens) :
    Prop where
  avoid : ∀ f ∈ H, ∀ x ∈ U, f x ∉ B
  adm {L : Type} [Field L] [Algebra.EssFiniteType ℤ L] (t : Sp L ⟶ U.toScheme)
    {W : Scheme.{0}} {j : W ⟶ Z} {q : W ⟶ Sp L}
    (sq : IsPullback j q π (t ≫ U.ι)) {Q : Set (Sp L ⟶ W)}
    (rat : ∀ x ∈ Q, x ≫ q = 𝟙 _)
    (values : ∀ x ∈ Q, ∃ f ∈ H, x ≫ j = t ≫ U.ι ≫ f) :
    Admissible q (j ⁻¹' B) Q

variable {π : Z ⟶ C} {B : Set Z} {H : Set (C ⟶ Z)}

private lemma control_integral {U : C.Opens} {u : U.toScheme ⟶ Sp A}
    {m : M ⟶ Sp A} [LocallyOfFiniteType m] [QuasiCompact m]
    {R : Scheme.{0}} {l : R ⟶ M} {r : R ⟶ U.toScheme} {g : R ⟶ Z}
    (pb : IsPullback l r m u) (hg : g ≫ π = r ≫ U.ι)
    (avoid : ∀ z, g z ∉ B)
    (lift : ∀ f ∈ H, ∃ (s : Sp A ⟶ M) (h : U.toScheme ⟶ R),
      s ≫ m = 𝟙 _ ∧ h ≫ l = u ≫ s ∧ h ≫ r = 𝟙 _ ∧ h ≫ g = U.ι ≫ f) :
    Control π B H U where
  avoid f hf x hx := by
    obtain ⟨_, h, -, -, -, e⟩ := lift f hf
    change (U.ι ≫ f) ⟨x, hx⟩ ∉ B
    rw [← e]
    exact avoid _
  adm {L} _ _ t {W} {j} {q} sq {Q} rat values := by
    let v := sq.lift (pullback.fst r t ≫ g) (pullback.snd r t) (by
      rw [Category.assoc, hg, pullback.condition_assoc])
    have vj : v ≫ j = pullback.fst r t ≫ g := sq.lift_fst ..
    have vq : v ≫ q = pullback.snd r t := sq.lift_snd ..
    have sqv : IsPullback (pullback.fst r t ≫ l) (v ≫ q) m (t ≫ u) := by
      rw [vq]
      exact (IsPullback.of_hasPullback ..).paste_horiz pb
    refine admissible_of_diagram rat sqv ?_ ?_
    · intro z
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, vj]
      exact avoid _
    intro x hx
    obtain ⟨f, hf, xj⟩ := values x hx
    obtain ⟨s, h, sm, hl, hr, he⟩ := lift f hf
    refine ⟨s, pullback.lift (t ≫ h) (𝟙 _) (by rw [Category.assoc, hr,
      Category.comp_id, Category.id_comp]), sm, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, Category.assoc, hl, Category.assoc]
    apply sq.hom_ext
    · rw [Category.assoc, vj, pullback.lift_fst_assoc, Category.assoc, he, xj]
    · rw [Category.assoc, vq, pullback.lift_snd, rat x hx]

private lemma control_empty {U : C.Opens} (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (avoid : ∀ z ∈ B, π z ∉ U) :
    Control π B H U where
  avoid f hf x hx mem := avoid _ mem (by
    rw [← Scheme.Hom.comp_apply, sec f hf]
    exact hx)
  adm t _ _ q sq _ rat _ := by
    refine ⟨rat, .inl (Set.eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro z mem
    exact avoid _ mem (by
      rw [← Scheme.Hom.comp_apply, sq.w]
      exact (t _).property)

private lemma control [IsIntegral C] [IsLocallyNoetherian C] [IsProper π]
    {η : Sp K ⟶ C} (hη : IsGenericInclusion η) (hB : IsClosed B)
    {p : X ⟶ Sp K} {j : X ⟶ Z} (sq : IsPullback j p π η)
    {P : Set (Sp K ⟶ X)} (hP : Admissible p (j ⁻¹' B) P)
    (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (gen : ∀ f ∈ H, ∃ x ∈ P, x ≫ j = η ≫ f) :
    ∃ U : C.Opens, genericPoint C ∈ U ∧ Control π B H U := by
  let o := IsLocalRing.closedPoint K
  by_cases hd : j ⁻¹' B = ∅
  · refine ⟨⟨(π '' B)ᶜ, (π.isClosedMap _ hB).isOpen_compl⟩, ?_,
      control_empty sec (fun z hz e => e ⟨z, hz, rfl⟩)⟩
    rintro ⟨z, hz, e⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback sq z o
      (e.trans (hη.apply_eq _).symm)
    exact Set.eq_empty_iff_forall_notMem.mp hd y hz
  obtain ⟨U, e, rfl, A, _, _, u, M, m, _, _, R, l, r, g, pb, hg, av, lift⟩ :=
    hP.spread hd hη π j sq.w hB le_rfl
  refine ⟨U, by rw [← hη.apply_eq o]; exact (e o).property,
    control_integral pb hg av ?_⟩
  intro f hf
  obtain ⟨x, hx, xj⟩ := gen f hf
  obtain ⟨s, t, sm, tl, tr, eq⟩ := lift x hx
  refine ⟨s, t, sm, tl, tr, ?_⟩
  have := hη.isDominant
  have := IsDominant.of_comp_of_isOpenImmersion e U.ι
  apply ext_of_isDominant_of_isSeparated π _ e
  · rw [eq, xj, Category.assoc]
  · rw [Category.assoc, hg, ← Category.assoc, tr, Category.assoc U.ι,
      sec f hf, Category.id_comp, Category.comp_id]

/-! ### Finiteness in fibres -/

variable {k L : Type} [Field k] [Field L]

/-- The fibre at a closed point is a closed subscheme in the base-changed
total space. Thus its exceptional set is contained in the inverse image of
the total space exceptional set. -/
private lemma exceptional_subvariety {p : Z ⟶ Sp k} (props : ExceptionalProperties p B)
    {W : Scheme.{0}} (j : W ⟶ Z) [IsClosedImmersion j]
    (q : W ⟶ Sp L) (i : Sp L ⟶ Sp k) (e : j ≫ p = q ≫ i) :
    exceptional q (j ⁻¹' B) ⊆ j ⁻¹' exceptional p B := by
  suffices ∃ h, h ≫ pullback.fst p i = j ∧ h ≫ pullback.snd p i = q by
    obtain ⟨h, rfl, rfl⟩ := this
    have := IsClosedImmersion.of_comp h (pullback.fst p i)
    change _ ⊆ h ⁻¹' (pullback.fst p i ⁻¹' exceptional p B)
    rw [props.baseChange (IsPullback.of_hasPullback p i)]
    exact exceptional_mono (pullback.snd p i) (pullback.fst p i ⁻¹' B) h
  exact ⟨pullback.lift j q e, pullback.lift_fst .., pullback.lift_snd ..⟩

variable {c : C ⟶ Sp k} {U : C.Opens} [IsProjective π]

private lemma Control.finite (ctrl : Control π B H U)
    (hB : IsClosed B) (props : ExceptionalProperties (π ≫ c) B)
    [Algebra.EssFiniteType ℤ L] (ih : Finiteness L)
    (t : Sp L ⟶ U.toScheme) [IsClosedImmersion (t ≫ U.ι)]
    (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (good : ∀ f ∈ H, ∀ z, ((t ≫ U.ι) ≫ f) z ∉ exceptional (π ≫ c) B) :
    (((t ≫ U.ι) ≫ ·) '' H).Finite := by
  let j := pullback.fst π (t ≫ U.ι)
  let q := pullback.snd π (t ≫ U.ι)
  have sq : IsPullback j q π (t ≫ U.ι) := .of_hasPullback ..
  have hj : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (pullback.fst π (t ≫ U.ι)))
  have hq : IsProjective q := inferInstanceAs
    (IsProjective (pullback.snd π (t ≫ U.ι)))
  let Q := {x | x ≫ q = 𝟙 _ ∧ ∃ f ∈ H, x ≫ j = t ≫ U.ι ≫ f}
  have hadm : Admissible q (j ⁻¹' B) Q :=
    ctrl.adm t sq (fun _ hx => hx.1) (fun _ hx => hx.2)
  have fin : Q.Finite := by
    apply ih q (hB.preimage j.continuous) hadm
    rintro x ⟨-, f, hf, e⟩ z mem
    apply good f hf z
    rw [Category.assoc, ← e]
    exact exceptional_subvariety props j q ((t ≫ U.ι) ≫ c) (by
      rw [← Category.assoc, sq.w, Category.assoc]) mem
  refine (fin.image (· ≫ j)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  beta_reduce
  rw [Category.assoc]
  exact ⟨sq.lift (t ≫ U.ι ≫ f) (𝟙 _) (by
    rw [Category.assoc, Category.assoc, sec f hf, Category.id_comp,
      Category.comp_id]), ⟨sq.lift_snd .., f, hf, sq.lift_fst ..⟩, sq.lift_fst ..⟩

variable [Algebra.EssFiniteType ℤ k] [IsProjective c]

/-! ### Induction step -/

variable [IsIntegral C] [SmoothOfRelativeDimension 1 c] {η : Sp K ⟶ C}

include c in
omit [Algebra.EssFiniteType ℤ k] in
private lemma section_extend (hη : IsGenericInclusion η)
    (x : Sp K ⟶ Z) (e : x ≫ π = η) :
    ∃ f : C ⟶ Z, η ≫ f = x ∧ f ≫ π = 𝟙 C := by
  have := IsProjective.isProper c
  have := IsProjective.isProper π
  obtain ⟨j, hj⟩ := hη
  obtain ⟨U, hu, g, he, hg⟩ := spread_out_of_isGermInjective'
    (𝟙 C) π (x := genericPoint C) (j.inv ≫ x) (by
      rw [Category.comp_id, Category.assoc, e, ← hj, j.inv_hom_id_assoc])
  rw [Category.comp_id] at hg
  have : IsDominant U.ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hu⟩
  obtain ⟨f, rfl, hf⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.extend c (π ≫ c) U.ι g
    (by rw [← Category.assoc, hg])
  refine ⟨f, ?_, ext_of_isDominant_of_isSeparated c
    (by rw [Category.assoc, hf, Category.id_comp]) U.ι
    (by rw [← Category.assoc, hg, Category.comp_id])⟩
  rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] at he
  rw [← hj, Category.assoc, ← he, j.hom_inv_id_assoc]

variable [CharZero k] [GeometricallyIntegral c]

private lemma marked_finite
    (ih : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L], Finiteness L)
    (hη : IsGenericInclusion η) (hB : IsClosed B)
    (props : ExceptionalProperties (π ≫ c) B)
    {p : X ⟶ Sp K} {j : X ⟶ Z} (sq : IsPullback j p π η)
    {P : Set (Sp K ⟶ X)} (hP : Admissible p (j ⁻¹' B) P) :
    Set.Finite {x ∈ P | val x ∉ j ⁻¹' exceptional (π ≫ c) B} := by
  have := IsProjective.isProper c
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let H := {f : C ⟶ Z | f ≫ π = 𝟙 C ∧ f (genericPoint C) ∉ exceptional (π ≫ c) B ∧
    ∃ x ∈ P, x ≫ j = η ≫ f}
  have sec (f) (hf : f ∈ H) : f ≫ π = 𝟙 C := hf.1
  obtain ⟨U, hU, ctrl⟩ := control hη hB sq hP sec (fun _ hf => hf.2.2)
  obtain ⟨fin, -⟩ := curve_finite c U.isOpen.isClosed_compl
    (fun e => e.ge (Set.mem_univ _) hU)
  have hH : H.Finite := by
    have := curve_nontrivial c
    have := IsProjective.comp π c
    obtain ⟨N, h⟩ := one_point c (π ≫ c) hB props fin H (by
      intro f hf
      obtain ⟨x, y, hne⟩ := exists_pair_ne C
      refine ⟨by rw [← Category.assoc, hf.1, Category.id_comp],
        ⟨x, y, ?_⟩, fun z hx hy => ctrl.avoid f hf z hy hx, fun e => hf.2.1 (e.ge (Set.mem_univ _))⟩
      refine ne_of_apply_ne π ?_
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hf.1]
      exact hne)
    obtain ⟨L, _, _, _, t, _, eq, hd⟩ := high_point c U hU (N+1)
    obtain ⟨good, inj⟩ := h _ eq hd
    have := Algebra.EssFiniteType.comp ℤ k L
    exact (ctrl.finite hB props (ih L) t sec good).of_finite_image inj
  have := hη.isPreimmersion
  have := sq.mono_fst_of_mono
  refine Set.Finite.of_finite_image (f := (· ≫ j)) ((hH.image (η ≫ ·)).subset ?_)
    (fun _ _ _ _ => (cancel_mono j).mp)
  rintro _ ⟨x, ⟨hx, good⟩, rfl⟩
  obtain ⟨f, e, ef⟩ := section_extend (c := c) (π := π) hη (x ≫ j) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hP.rational x hx, Category.id_comp])
  refine ⟨f, ⟨ef, ?_, x, hx, e.symm⟩, e⟩
  let p : Sp K := IsLocalRing.closedPoint K
  rw [← hη.apply_eq p, ← Scheme.Hom.comp_apply, e]
  exact good

variable (c) in
include c in
public lemma specialize_step (exc : ExceptionalLocusTheorem) (mark : TotalSpaceMarking) [CharZero K]
    (hη : IsGenericInclusion η)
    (ih : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L], Finiteness L) :
    ¬ Problem K := by
  rintro ⟨X, p, _, _, _, D, hD, neD, genD, P, hP, -, many⟩
  obtain ⟨Z, π, j, B, _, _, _, sq, hB, neB, rfl, genB⟩ := mark c hη p hD neD genD
  have props := (exc _ hB neB).props genB
  apply many _ (props.closed.preimage j.continuous) _
    (marked_finite ih hη hB props sq hP)
  intro e
  refine props.ne_univ (Set.eq_univ_of_forall fun z =>
    closure_minimal ?_ props.closed (j.denseRange z))
  exact Set.preimage_eq_univ_iff.mp e

end OAI.NumberTheory.Vojta.Geometry.Lang
