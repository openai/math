module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.IntegralModels
import OAI.NumberTheory.Transcendence.Geo.Point.Model
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Fortification

Proof of the scaling trick (relative version), adapted from
`One/M/Mark/Rescale`.

Take projective closure of the cube diagram over R[t], including
its map to projective space. Pulling back the closed faces we are
assured they remain separated. Over S we know they cover at the origin,
and (similarly) that the boundary maps into the zeroth at the origin.

The latter two facts hold over R in a second model obtained by
t ↦ m·s for sufficiently divisible m in M, and again taking closure.
Indeed on any affine open in the violation locus of the first model
(e.g. complement of the faces), t divides some element of M, hence
divides m, so that in the second model after cancelling, s is a unit
over this open. We only need finitely many such opens.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

namespace Fortification

open MumfordTate.M AlgebraicGeometry CategoryTheory Polynomial Filter

variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
  (M : Submonoid B) [IsLocalization M S]

local notation "φBS" => algebraMap B S
local notation "cart" => SFT.Cart (Sp.map (scale φBS 1))
local notation "ZZ" => SFT (Sp B[X])
local notation "FF" => SFT (Sp S[X])

private abbrev changeParam (n : M) := scale (.id B) n

private def divisible : Filter M :=
  map (fun s : Finset M => ∏ i ∈ s, i) atTop

private lemma ne_bot : (divisible M).NeBot := by
  classical
  unfold divisible
  infer_instance

private lemma divisible_dvd (m : M) :
    ∀ᶠ (n : M) in divisible M, (m : B) ∣ (n : B) := by
  classical
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop ({m} : Finset M)] with s hs
  have h : m ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem (fun i => i) (hs (Finset.mem_singleton_self _))
  exact map_dvd M.subtype h

open Beacon

private lemma bad_affine
    {Y : ZZ} {F : FF} (a : cart F Y)
    {R : Type} [CommRing R] (i : Sp R ⟶ Y.X)
    (bad : ∀ x ∈ zeroFiber F, a.hom x ∉ Set.range i) :
    ∀ᶠ (n : M) in divisible M, Sp.pre (i ≫ Y.π) X ∣ Sp.pre (i ≫ Y.π) (C n) := by
  let φ := Sp.pre (i ≫ Y.π)
  let I := Ideal.span {φ X}
  let q := Ideal.Quotient.mk I
  let b := q.comp (φ.comp C)
  let N := M.map b
  let K := Localization N
  let l := algebraMap (R ⧸ I) K
  have h : Subsingleton K := by
    by_contra! h
    let η : S →+* K := IsLocalization.lift (M := M) (g := l.comp b)
      (fun y => IsLocalization.map_units K (⟨b y, y, y.property, rfl⟩ : N))
    let r := l.comp q
    have hr : r (φ X) = 0 := by
      have hq : q (φ X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
      rw [show r (φ X) = l (q (φ X)) from rfl, hq, map_zero]
    let θ := eval₂RingHom η 0
    have hθ : θ X = 0 := by simp [θ]
    have e : r.comp φ = θ.comp (scale φBS 1) := by
      ext y
      · simp only [RingHom.comp_apply, scale_C]
        simp [θ, η]
        rfl
      · simp [hr, hθ]
    obtain ⟨j, hj, hj'⟩ := a.pb.exists_lift (Sp.map r ≫ i) (Sp.map θ) (by
      rw [Category.assoc, ← Sp.map_comp θ, ← e, Sp.map_comp r φ,
        show Sp.map φ = _ from Sp.map_pre _])
    obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
    refine bad (j x) ?_ ⟨Sp.map r x, ?_⟩
    · change X ∈ ((j ≫ F.π) x).asIdeal
      rw [hj']
      exact show θ X ∈ x.asIdeal by rw [hθ]; exact Ideal.zero_mem _
    · change (Sp.map r ≫ i) x = (j ≫ a.hom) x
      rw [hj]
  obtain ⟨m, hm, he⟩ := show 0 ∈ N from IsLocalization.subsingleton_iff.mp h
  have hdvd : φ X ∣ φ (C m) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  filter_upwards [divisible_dvd M ⟨m, hm⟩] with n hn
  exact hdvd.trans (map_dvd (φ.comp C) hn)

private def DenseRat (Y : ZZ) : Prop :=
  ∀ n : M, Dense {y | C (n : B) ∉ (Y.π y).asIdeal}

private lemma denseRat {Y : ZZ} {F : FF} (s : S)
    (a : SFT.Cart (Sp.map (scale φBS s)) F Y)
    [IsDominant a.hom] :
    DenseRat M Y := by
  intro m
  refine a.hom.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  change C (m : B) ∉ ((a.hom ≫ Y.π) x).asIdeal
  rw [a.pb.w]
  change scale φBS s (C (m : B)) ∉ (F.π x).asIdeal
  rw [scale_C]
  have := (F.π x).isPrime
  exact (F.π x).asIdeal.notMem_of_isUnit ((IsLocalization.map_units S m).map C)

/-- After cancelling a dense non-vanishing factor, the new parameter
is invertible pointwise. -/
private lemma avoids_affine
    (n : M) {Y : ZZ} {R : Type} [CommRing R]
    (i : Sp R ⟶ Y.X) [IsOpenImmersion i]
    (hi : Sp.pre (i ≫ Y.π) X ∣ Sp.pre (i ≫ Y.π) (C (n : B)))
    {W : ZZ} (hd : DenseRat M W)
    (r : W.X ⟶ Y.X) (hr : r ≫ Y.π = W.π ≫ Sp.map (changeParam M n))
    (x : W.X) (hx : x ∈ zeroFiber W) : r x ∉ Set.range i := by
  intro hx'
  let U : W.X.Opens :=
    ⟨_, i.isOpenEmbedding.isOpen_range.preimage r.continuous⟩
  obtain ⟨A, j, _, ⟨q, hq⟩, hj⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show x ∈ U from hx')
  change Sp A ⟶ W.X at j
  let g := IsOpenImmersion.lift i (j ≫ r) (by
    rintro _ ⟨z, rfl⟩; exact hj ⟨z, rfl⟩)
  let μ := Sp.pre (j ≫ W.π)
  have em (z : PrimeSpectrum A) (f : B[X]) :
      μ f ∈ z.asIdeal ↔ f ∈ (W.π (j z)).asIdeal := by
    change f ∈ ((Sp.map (Sp.pre (j ≫ W.π))) z).asIdeal ↔ _
    rw [Sp.map_pre]; rfl
  have hxμ : μ X ∈ q.asIdeal := (em q X).2 (hq.symm ▸ hx)
  have e : (Sp.pre g).comp (Sp.pre (i ≫ Y.π)) = μ.comp (changeParam M n) := by
    rw [← Sp.pre_map ((Sp.pre g).comp _), ← Sp.pre_map (μ.comp _),
        Sp.map_comp, Sp.map_comp, Sp.map_pre, Sp.map_pre,
        show Sp.map μ = _ from Sp.map_pre _,
        ← Category.assoc, show g ≫ i = j ≫ r from IsOpenImmersion.lift_fac ..,
        Category.assoc, hr, Category.assoc]
  have e' : Sp.pre g (Sp.pre (i ≫ Y.π) X) = μ (C (n : B)) * μ X := by
    simpa [changeParam] using congrArg (fun φ => φ X) e
  have hdvd := map_dvd (Sp.pre g) hi
  have e'' : Sp.pre g (Sp.pre (i ≫ Y.π) (C (n : B))) = μ (C (n : B)) := by
    simpa [changeParam] using congrArg (fun φ => φ (C (n : B))) e
  rw [e', e''] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  let t := 1 - μ X * c
  have ez : μ (C (n : B)) * t = 0 := by
    dsimp only [t]
    rw [mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
  have hd' := (hd n).preimage j.isOpenEmbedding.isOpenMap
  have hz : q ∈ PrimeSpectrum.zeroLocus {t} := by
    refine closure_minimal ?_ (PrimeSpectrum.isClosed_zeroLocus _) (hd' q)
    intro z hz
    have hm : μ (C (n : B)) ∉ z.asIdeal := by
      simpa using (em z (C (n : B))).not.mpr hz
    have hz' : t ∈ z.asIdeal :=
      (z.isPrime.mem_or_mem (by rw [ez]; exact z.asIdeal.zero_mem)).resolve_left hm
    exact Set.singleton_subset_iff.mpr hz'
  have : 1 - μ X * c ∈ q.asIdeal := hz (Set.mem_singleton _)
  have hqprime := q.isPrime
  exact q.asIdeal.one_notMem (by simpa using q.asIdeal.add_mem this (q.asIdeal.mul_mem_right c hxμ))

private def Avoid (n : M) (Y : ZZ) (badSet : Set Y.X) : Prop :=
  ∀ (W : ZZ), DenseRat M W →
    ∀ r : W.X ⟶ Y.X, r ≫ Y.π = W.π ≫ Sp.map (changeParam M n) →
      ∀ x ∈ zeroFiber W, r x ∉ badSet

/-- The rescaling observation. -/
private lemma eventually_avoid {Y : ZZ} {F : FF} (a : cart F Y)
    (badSet : Set Y.X) (ho : IsOpen badSet) (hc : IsCompact badSet)
    (bad : ∀ x ∈ zeroFiber F, a.hom x ∉ badSet) :
    ∀ᶠ n in divisible M, Avoid M n Y badSet := by
  refine hc.induction_on
    (p := fun s => ∀ᶠ n in divisible M, Avoid M n Y s) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ => id
  · exact fun _ _ h h' => h'.mono fun _ e W d r w x x0 hx => e W d r w x x0 (h hx)
  · exact fun _ _ h h' => (h.and h').mono fun _ e W d r w x x0 hx =>
      hx.elim (e.1 W d r w x x0) (e.2 W d r w x x0)
  · intro y hy
    obtain ⟨R, i, _, hi, hsub⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (U := ⟨badSet, ho⟩) hy
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (i.isOpenEmbedding.isOpen_range.mem_nhds hi), ?_⟩
    exact (bad_affine M a i fun x x0 hx => bad x x0 (hsub hx)).mono
      fun n e _ d => avoids_affine M n i e d

include M in
private lemma scale_flat_mono {s : S} (hs : IsUnit s) :
    Flat (Sp.map (scale φBS s)) ∧ Mono (Sp.map (scale φBS s)) := by
  let := Polynomial.algebra B S
  have := Polynomial.isLocalization M S
  let i := algebraMap B[X] S[X]
  have : IsPreimmersion (Sp.map i) :=
    IsPreimmersion.of_isLocalization ((M).map C)
  have : Flat (Sp.map i) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ ((M).map C)))
  let d (a : S) := eval₂RingHom C (C a * X)
  have dinv (a b : S) (h : b * a = 1) :
      Sp.map (d a) ≫ Sp.map (d b) = 𝟙 _ := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext <;> simp [d, ← mul_assoc, ← C_mul, h]
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hs
  have : IsIso (Sp.map (d s)) :=
    ⟨Sp.map (d t), dinv _ _ (by rwa [mul_comm]), dinv _ _ ht⟩
  have e : scale φBS s = (d s).comp i := by
    change _ = (d s).comp (mapRingHom _)
    ext <;> simp [d]
  rw [e, Sp.map_comp]
  exact ⟨inferInstance, inferInstance⟩

private lemma preimage_comp {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Set Z) :
    ((f ≫ g) : _ → _) ⁻¹' s = (f : _ → _) ⁻¹' ((g : _ → _) ⁻¹' s) := rfl

open Limits in
private lemma compact_preimage {Y : ZZ} {m : Type} [Finite m]
    (f : Y.X ⟶ PSpace m) {V : Set (PSpace m)} (ho : IsOpen V) :
    IsCompact ((f : _ → _) ⁻¹' V) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  let fst := (prod.fst : Sp ℤ ⨯ PSpace m ⟶ _)
  let snd := (prod.snd : Sp ℤ ⨯ PSpace m ⟶ _)
  have := LocallyOfFiniteType.isLocallyNoetherian fst
  have := QuasiCompact.compactSpace_of_compactSpace fst
  have : AlgebraicGeometry.IsNoetherian (Sp ℤ ⨯ PSpace m) := {}
  rw [← prod.lift_snd (Y.π ≫ Sp.map (Int.castRingHom _)) f, preimage_comp]
  exact QuasiCompact.isCompact_preimage
    (f := prod.lift (Y.π ≫ Sp.map (Int.castRingHom _)) f) _ (ho.preimage snd.continuous)
    (TopologicalSpace.NoetherianSpace.isCompact _)

private lemma cast_app_hom {R T : Scheme.{0}} {f f' : R ⟶ T}
    {J : Type} [SmallCategory J] {F : J ⥤ SFT R} {G : J ⥤ SFT T}
    (a : SFT.CartNat f F G) (e : f = f') (j) :
    ((a.cast e).app j).hom = (a.app j).hom := rfl

private lemma main
    {α : Type} [Finite α] {r : ℕ}
    {F : Cube α ⥤ FF} (b : Beacon F r)
    (ht : Toric b)
    (proj : ∀ i, IsProjective (F.obj i).π) :
    ∃ (d : M) (s : S), φBS d.val * s = 1 ∧ HasModel b (scale φBS s) := by
  classical
  obtain ⟨z, w, closed, sep, faces⟩ := ht
  obtain ⟨_, _⟩ := scale_flat_mono M (s := (1 : S)) isUnit_one
  have : Finite (Cube α) := Finite.of_injective Opposite.unop Opposite.unop_injective
  -- First model
  obtain ⟨Y, a, hY, -, h⟩ :=
    SFT.exists_projective_model_coordinate F proj (Sp.map (scale φBS 1))
      (fun j => (F.map (Cube.stop j)).hom ≫ z)
  obtain ⟨f, hf⟩ := h Cube.empty
  rw [Subsingleton.elim (Cube.stop (Cube.empty (ι := α))) (𝟙 _), F.map_id,
    SFT.id_hom, Category.id_comp] at hf
  let V i := (f : _ → _) ⁻¹' w i
  have cl i : IsClosed (V i) := (closed i).preimage f.continuous
  have face i : b.face i = ((a.app Cube.empty).hom : _ → _) ⁻¹' V i := by
    rw [faces, ← hf]; rfl
  -- Choose scale
  have cover := eventually_avoid M (a.app Cube.empty) _
    (isClosed_iUnion_of_finite cl).isOpen_compl
    (by
      simpa only [Set.preimage_compl, Set.preimage_iUnion] using
        compact_preimage f (isClosed_iUnion_of_finite closed).isOpen_compl)
    fun x hx hbad => by
      obtain ⟨i, hi⟩ := b.cover x hx
      rw [face] at hi
      exact hbad (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have boundary (i : α) := eventually_avoid M (a.app (.one i)) _
    ((cl 0).preimage (Y.map (Cube.stop (.one i))).hom.continuous).isOpen_compl
    (compact_preimage ((Y.map (Cube.stop (.one i))).hom ≫ f) (closed 0).isOpen_compl)
    fun x hx hbad => by
      have hgood := b.boundary i hx
      rw [face] at hgood
      apply hbad
      change ((a.app (.one i)).hom ≫ (Y.map (Cube.stop (.one i))).hom) x ∈ V 0
      rw [← a.naturality]
      exact hgood
  have := ne_bot M
  obtain ⟨n, hcov, hbd⟩ := (cover.and (eventually_all.mpr boundary)).exists
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units S n)
  refine ⟨n, s, hs, ?_⟩
  obtain ⟨_, _⟩ := scale_flat_mono M
    (isUnit_iff_exists_inv.mpr ⟨_, (mul_comm s _).trans hs⟩)
  -- Second model
  let e := a.cast (show Sp.map (scale φBS 1) =
    Sp.map (scale φBS s) ≫ Sp.map (changeParam M n) by
      rw [← Sp.map_comp, changeParam, scale_comp, hs]
      rfl)
  obtain ⟨W, a', r', hW, dom, agree, hw, nat⟩ :=
    SFT.exists_projective_model_over F proj (Sp.map (scale φBS s)) (Sp.map (changeParam M n))
      Y hY (fun i => (e.app i).hom) (fun i => (e.app i).pb.w)
  have hd i : DenseRat M (W.obj i) := by
    have : QuasiCompact (a'.app i).hom :=
      MorphismProperty.of_isPullback (a'.app i).pb.flip (by infer_instance)
    exact denseRat M s (a'.app i)
  -- Pull the faces
  let bw : Beacon W r := {
    face i := (r' Cube.empty : _ → _) ⁻¹' V i
    closed i := (cl i).preimage (r' _).continuous
    cover x hx := by
      change ∃ i, r' Cube.empty x ∈ V i
      exact Set.mem_iUnion.mp (not_not.mp (hcov _ (hd _) _ (hw _) x hx))
    separated x _ := sep (f (r' _ x))
    boundary i := by
      intro x hx
      change ((W.map (Cube.stop (.one i))).hom ≫ r' _) x ∈ V 0
      rw [nat _ (e.naturality _)]
      exact not_not.mp (hbd i _ (hd _) _ (hw _) x hx)
  }
  refine ⟨W, a', bw, dvd_scale _ _, hW, ?_⟩
  apply Beacon.ext
  funext i
  rw [baseChange_face, face]
  have eq : bw.face i = (r' Cube.empty : _ → _) ⁻¹' V i := rfl
  have cast_eq (j) : (e.app j).hom = (a.app j).hom := by
    unfold e
    exact cast_app_hom ..
  rw [eq, ← preimage_comp, agree, cast_eq]

end Fortification

public theorem Fortify.of_hypotheses : Fortify :=
  ⟨@Fortification.main⟩

open MumfordTate.M AlgebraicGeometry CategoryTheory Polynomial

/-- Given a family of points, and submonoid of allowed denominators
(e.g. positive, computable, small), if every function has such a family of
denominators then one can achieve integral models using an allowed scaling. -/
public theorem fortify_points
    {A : Type} [CommRing A]
    {α : Type} [Finite α] {r : ℕ}
    {F : Cube α ⥤ SFT (Sp A[X])}
    (b : Beacon F r) (ht : Toric b) (hp : ∀ i, IsProjective (F.obj i).π)
    {ι : Type} {K : ι → Type} [∀ x, Field (K x)]
    (φ : ∀ x, A →+* K x)
    (O : ∀ x, Subring (K x))
    (M : Submonoid (∀ x, O x))
    (hn : ∀ d ∈ M, ∀ x, (d x : K x) ≠ 0)
    (hc : ∀ a : A, ∃ d ∈ M, ∀ x, φ x a * d x ∈ O x) :
    ∃ d ∈ M, ∀ (x : ι)
      (G : Cube α ⥤ SFT (Sp (K x)[X]))
      (g : SFT.CartNat (Sp.map (mapRingHom (φ x))) G F),
      HasModel (b.baseChange g (by simp)) (scale (O x).subtype ((d x : K x)⁻¹)) := by
  let S := Localization M
  let f := algebraMap (∀ x, O x) S
  let ev (x : ι) := Pi.evalRingHom (fun x => ↥(O x)) x
  let g (x : ι) : S →+* K x :=
    IsLocalization.lift (M := M) (g := (O x).subtype.comp (ev x))
      fun m => (hn _ m.property x).isUnit
  have gf (x : ι) (c : ∀ x, O x) : g x (f c) = c x :=
    IsLocalization.lift_eq _ c
  have inj (u v : S) (h : ∀ x, g x u = g x v) : u = v := by
    rw [← sub_eq_zero]
    obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj M (u-v)
    change (u-v)*f d = f a at e
    have az : a = 0 := by
      funext x
      refine Subtype.ext ?_
      change (a x : K x) = 0
      rw [← gf, ← e, map_mul, map_sub, h, sub_self, zero_mul]
    exact (IsLocalization.map_units S d).mul_right_cancel (by rw [e, az, map_zero, zero_mul])
  have lift (a : A) : ∃ y : S, ∀ x, g x y = φ x a := by
    obtain ⟨d, hd, h⟩ := hc a
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units S (⟨d, hd⟩ : M))
    refine ⟨f (fun x => ⟨_, h x⟩) * s, fun x => ?_⟩
    rw [map_mul, gf]
    change φ x a * (d x : K x) * _ = _
    rw [mul_assoc, ← gf, ← map_mul, hs, map_one, mul_one]
  choose h hh using lift
  let h' : A →+* S := {
    toFun := h
    map_one' := inj _ _ (by simp [hh])
    map_mul' _ _ := inj _ _ (by simp [hh])
    map_zero' := inj _ _ (by simp [hh])
    map_add' _ _ := inj _ _ (by simp [hh]) }
  let c := SFT.cartNat F (Sp.map (mapRingHom h') : Sp S[X] ⟶ _)
  obtain ⟨d, s, hs, hmodel⟩ := Fortify.of_hypotheses.exists_scale M
    (b.baseChange c (by simp)) (ht.baseChange c _)
    (fun i => IsProjective.of_isPullback (c.app i).pb (hp i))
  refine ⟨d, d.property, fun x G a => ?_⟩
  let u := a.factor c (Sp.map (mapRingHom (g x))) (by
    rw [← Sp.map_comp]; congr 1
    ext <;> simp [h', hh])
  have e : b.baseChange a (by simp) =
      (b.baseChange c (by simp)).baseChange u (by simp) := by
    apply Beacon.ext
    funext i
    simp only [Beacon.baseChange_face, ← Fortification.preimage_comp]
    rw [show (u.app _).hom ≫ _ = _ from SFT.CartNat.factor_hom ..]
  rw [e]
  apply (hmodel.baseChange u (by simp)).factor (dvd_scale ..)
    (mapRingHom (ev x)) (by simp)
  have gx : (d.val x : K x)⁻¹ = g x s := by
    apply inv_eq_of_mul_eq_one_right
    rw [← gf, ← map_mul, hs, map_one]
  rw [gx]
  ext <;> simp [show algebraMap _ S = f from rfl, gf, ev]

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
