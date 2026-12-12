module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkRescaleSpec
import OAI.NumberTheory.Transcendence.Geo.Point.Model
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Integral beacon models via rescaling

We prove the rescaling theorem. See its interface in `RescaleSpec`.

Take projective closure of the cube diagram over ℤ[t], including
its map to projective space. Pulling back the closed faces we are
assured they remain separated. Over ℚ we know they cover at the origin,
and (similarly) that the boundary maps into the zeroth at the origin.

The latter two facts hold integrally in a second model obtained by
t ↦ N·s for sufficiently divisible positive N and again taking closure.
Indeed on any affine open in the violation locus of the first model
(e.g. complement of the faces), t divides some positive integer, hence
divides N, so that in the second model after cancelling, s is a unit
over this open. We only need finitely many such opens.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon
namespace Rescale

open AlgebraicGeometry CategoryTheory Polynomial Filter

variable (p : Nat.Primes)

private def coeffN (n : ℕ) : ℕ := p.val * n.factorial

private lemma coeffN_ne (n : ℕ) : coeffN p n ≠ 0 :=
  mul_ne_zero p.prop.ne_zero (Nat.factorial_ne_zero _)

private def changeParam (n : ℕ) : ℤ[X] →+* ℤ[X] :=
  eval₂RingHom C ((coeffN p n : ℤ[X]) * X)

@[simp] private lemma changeParam_X (n : ℕ) :
    changeParam p n X = (coeffN p n : ℤ[X]) * X := by simp [changeParam]

private abbrev FF := SFT (Sp ℚ[X])
private abbrev ZZ := SFT (Sp ℤ[X])
private abbrev cart := SFT.Cart (Sp.map (scale p))

section Origin

open scoped nonZeroDivisors

/-- Bad affine: no rational points (geometric sense) at t=0.
Hence a divisibility. -/
private lemma bad_affine
    {Y : ZZ} {F : FF} (a : cart p F Y)
    {R : Type} [CommRing R] (i : Sp R ⟶ Y.X)
    (bad : ∀ x ∈ zeroFiber F, a.hom x ∉ Set.range i) :
    ∀ᶠ n in atTop, Sp.pre (i ≫ Y.π) X ∣ (coeffN p n : R) := by
  let φ := Sp.pre (i ≫ Y.π)
  let I := Ideal.span {φ X}
  let q := Ideal.Quotient.mk I
  let b := Int.castRingHom (R ⧸ I)
  let M := (ℤ⁰).map b
  let K := Localization M
  let l := algebraMap (R ⧸ I) K
  have h : Subsingleton K := by
    by_contra! h
    let η : ℚ →+* K := IsLocalization.lift (M := ℤ⁰) (g := l.comp b)
      (fun y => IsLocalization.map_units K (⟨b y, y, y.property, rfl⟩ : M))
    let r := l.comp q
    have hr : r (φ X) = 0 := by
      have hq : q (φ X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
      rw [show r (φ X) = l (q (φ X)) from rfl, hq, map_zero]
    let θ := eval₂RingHom η 0
    have hθ : θ X = 0 := by simp [θ]
    have e : r.comp φ = θ.comp (scale p) := by
      ext <;> simp [hr, hθ]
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
  obtain ⟨m, hm, he⟩ := show 0 ∈ M from IsLocalization.subsingleton_iff.mp h
  have hq : q (m : R) = 0 := by rw [map_intCast]; exact he
  have hdvd : φ X ∣ (m : R) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn
  refine hdvd.trans ?_
  have hm' : m.natAbs ∣ coeffN p n := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hm)) hn) _
  have hm'' : m ∣ (coeffN p n : ℤ) :=
    (Int.dvd_natAbs.mpr (dvd_refl m)).trans (by exact_mod_cast hm')
  simpa using map_dvd (Int.castRingHom R) hm''

private def DenseRat (Y : ZZ) : Prop :=
  ∀ m : ℕ, m ≠ 0 → Dense {y | (m : ℤ[X]) ∉ (Y.π y).asIdeal}

set_option backward.isDefEq.respectTransparency.types false in
private lemma denseRat {Y : ZZ} {F : FF} (a : cart p F Y) [IsDominant a.hom] :
    DenseRat Y := by
  intro m hm
  refine a.hom.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  change (m : ℤ[X]) ∉ ((a.hom ≫ Y.π) x).asIdeal
  rw [a.pb.w]
  change scale p m ∉ (F.π x).asIdeal
  rw [map_natCast]
  refine (F.π x).asIdeal.notMem_of_isUnit ?_
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  simpa using this.isUnit.map C

set_option backward.isDefEq.respectTransparency.types false in
/-- After cancelling a dense non-vanishing factor, the new parameter
is invertible pointwise. -/
private lemma avoids_affine
    (n : ℕ) {Y : ZZ} {R : Type} [CommRing R]
    (i : Sp R ⟶ Y.X) [IsOpenImmersion i]
    (hi : Sp.pre (i ≫ Y.π) X ∣ (coeffN p n : R))
    {W : ZZ} (hd : DenseRat W)
    (r : W.X ⟶ Y.X) (hr : r ≫ Y.π = W.π ≫ Sp.map (changeParam p n))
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
  have em (z : PrimeSpectrum A) (f : ℤ[X]) :
      μ f ∈ z.asIdeal ↔ f ∈ (W.π (j z)).asIdeal := by
    change f ∈ ((Sp.map (Sp.pre (j ≫ W.π))) z).asIdeal ↔ _
    rw [Sp.map_pre]; rfl
  have hxμ : μ X ∈ q.asIdeal := (em q X).2 (hq.symm ▸ hx)
  have e : (Sp.pre g).comp (Sp.pre (i ≫ Y.π)) = μ.comp (changeParam p n) := by
    rw [← Sp.pre_map ((Sp.pre g).comp _), ← Sp.pre_map (μ.comp _),
        Sp.map_comp, Sp.map_comp, Sp.map_pre, Sp.map_pre,
        show Sp.map μ = _ from Sp.map_pre _,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hr, Category.assoc]
  have e' : Sp.pre g (Sp.pre (i ≫ Y.π) X) = (coeffN p n : A) * μ X := by
    simpa using congrArg (fun φ => φ X) e
  have hdvd := map_dvd (Sp.pre g) hi
  rw [e', map_natCast] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  let t := 1 - μ X * c
  have ez : (coeffN p n : A) * t = 0 := by
    dsimp only [t]
    rw [mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
  have hd' := (hd _ (coeffN_ne p n)).preimage j.isOpenEmbedding.isOpenMap
  have hz : q ∈ PrimeSpectrum.zeroLocus {t} := by
    refine closure_minimal ?_ (PrimeSpectrum.isClosed_zeroLocus _) (hd' q)
    intro z hz
    have hm : (coeffN p n : A) ∉ z.asIdeal := by
      simpa using (em z (coeffN p n)).not.mpr hz
    have hz' : t ∈ z.asIdeal :=
      (z.isPrime.mem_or_mem (by rw [ez]; exact z.asIdeal.zero_mem)).resolve_left hm
    exact Set.singleton_subset_iff.mpr hz'
  have : 1 - μ X * c ∈ q.asIdeal := hz (Set.mem_singleton _)
  exact q.asIdeal.one_notMem (by simpa using q.asIdeal.add_mem this (q.asIdeal.mul_mem_right c hxμ))

private def Avoid (n : ℕ) (Y : ZZ) (B : Set Y.X) : Prop :=
  ∀ (W : ZZ), DenseRat W →
    ∀ r : W.X ⟶ Y.X, r ≫ Y.π = W.π ≫ Sp.map (changeParam p n) →
      ∀ x ∈ zeroFiber W, r x ∉ B

/-- The rescaling observation. -/
private lemma eventually_avoid {Y : ZZ} {F : FF} (a : cart p F Y)
    (B : Set Y.X) (ho : IsOpen B)
    (bad : ∀ x ∈ zeroFiber F, a.hom x ∉ B) :
    ∀ᶠ n in atTop, Avoid p n Y B := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  refine (TopologicalSpace.NoetherianSpace.isCompact B).induction_on
    (p := fun s => ∀ᶠ n in atTop, Avoid p n Y s) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ => id
  · exact fun _ _ h h' => h'.mono fun _ e W d r w x x0 hx => e W d r w x x0 (h hx)
  · exact fun _ _ h h' => (h.and h').mono fun _ e W d r w x x0 hx =>
      hx.elim (e.1 W d r w x x0) (e.2 W d r w x x0)
  · intro y hy
    obtain ⟨R, i, _, hi, hsub⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (U := ⟨B, ho⟩) hy
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (i.isOpenEmbedding.isOpen_range.mem_nhds hi), ?_⟩
    exact (bad_affine p a i fun x x0 hx => bad x x0 (hsub hx)).mono
      fun n e _ d => avoids_affine p n i e d

end Origin

open scoped nonZeroDivisors in
private lemma scale_flat_mono :
    Flat (Sp.map (scale p)) ∧ Mono (Sp.map (scale p)) := by
  let := Polynomial.algebra ℤ ℚ
  have := Polynomial.isLocalization ℤ⁰ ℚ
  let i := algebraMap ℤ[X] ℚ[X]
  have : IsPreimmersion (Sp.map i) :=
    IsPreimmersion.of_isLocalization ((ℤ⁰).map C)
  have : Flat (Sp.map i) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ ((ℤ⁰).map C)))
  let d (a : ℚ) := eval₂RingHom C (C a * X)
  have dinv (a b : ℚ) (h : b * a = 1) :
      Sp.map (d a) ≫ Sp.map (d b) = 𝟙 _ := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext <;> simp [d, ← mul_assoc, ← C_mul, h]
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have : IsIso (Sp.map (d p.val)) :=
    ⟨Sp.map (d (p.val : ℚ)⁻¹), dinv _ _ (inv_mul_cancel₀ hp), dinv _ _ (mul_inv_cancel₀ hp)⟩
  have e : scale p = (d p.val).comp i := by
    change _ = (d p.val).comp (mapRingHom _)
    ext <;> simp [d]
  rw [e, Sp.map_comp]
  exact ⟨inferInstance, inferInstance⟩

open scoped nonZeroDivisors in
private lemma clear_denom (u : ℚ[X]) :
    ∀ᶠ n : ℕ in atTop, ∃ v : ℤ[X],
      v.map (algebraMap ℤ ℚ) = u * (n.factorial : ℚ[X]) := by
  let := Polynomial.algebra ℤ ℚ
  have := Polynomial.isLocalization ℤ⁰ ℚ
  obtain ⟨⟨v, d, m, hm, rfl⟩, e⟩ := IsLocalization.surj ((ℤ⁰).map C) u
  change u * algebraMap ℤ[X] ℚ[X] (C m) = _ at e
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn
  have h : m ∣ (n.factorial : ℤ) := (Int.dvd_natAbs.mpr (dvd_refl m)).trans (by
    exact_mod_cast Nat.dvd_factorial
      (Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hm)) hn)
  obtain ⟨k, hk⟩ := h
  use v * C k
  change algebraMap ℤ[X] ℚ[X] (v * C k) = _
  rw [map_mul, ← e, mul_assoc, ← map_mul, ← C_mul, ← hk, map_natCast, map_natCast]

private lemma eventually_shape (d : ℚ[X]) (hz : d.coeff 0 = 0) (ho : d.coeff 1 = 1) :
    ∀ᶠ n in atTop, let a : ℚ := coeffN p n
      Shape p (C (a⁻¹) * d.comp (C a * X)) := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hz
  have h : q.coeff 0 = 1 := (coeff_X_mul q 0).symm.trans ho
  obtain ⟨u, hu⟩ := show X ∣ q - 1 from X_dvd_iff.mpr (by simp [h])
  rw [sub_eq_iff_eq_add.mp hu]
  filter_upwards [clear_denom u] with n hn
  intro a
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast coeffN_ne p n
  obtain ⟨v, hv⟩ := hn
  refine ⟨X * v.comp ((n.factorial : ℤ[X]) * X) + 1, by simp, ?_⟩
  rw [mul_comp, X_comp, ← mul_assoc, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ ha, C_1, one_mul]
  have e : (n.factorial : ℚ[X]) * (C (p.val : ℚ) * X) = C a * X := by
    simp [a, coeffN]; ring
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_X,
    Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_natCast, map_X, add_comp,
    add_comp, mul_comp, mul_comp, X_comp, X_comp, comp_assoc, mul_comp, X_comp,
    natCast_comp, e, hv, mul_comp, natCast_comp, ← e, one_comp, one_comp]
  ring

private lemma square (n : ℕ) (g : ℚ[X] →+* ℚ[X])
    (hg : g X = C (coeffN p n : ℚ) * X) :
    Sp.map g ≫ Sp.map (scale p) = Sp.map (scale p) ≫ Sp.map (changeParam p n) := by
  rw [← Sp.map_comp, ← Sp.map_comp]
  congr 1
  ext <;> simp [hg]
  ring

private lemma main : RescaleTheorem := by
  constructor
  intro α _ r p d hz ho F b proj z w closed sep faces
  classical
  obtain ⟨_, _⟩ := scale_flat_mono p
  have : Finite (Cube α) := Finite.of_injective Opposite.unop Opposite.unop_injective
  -- First model
  obtain ⟨Y, a, hY, -, h⟩ :=
    SFT.exists_projective_model_coordinate F proj (Sp.map (scale p))
      (fun j => (F.map (Cube.stop j)).hom ≫ z)
  obtain ⟨f, hf⟩ := h Cube.empty
  rw [Subsingleton.elim (Cube.stop (Cube.empty (ι := α))) (𝟙 _), F.map_id,
    SFT.id_hom, Category.id_comp] at hf
  let V i := (f : _ → _) ⁻¹' w i
  have cl i : IsClosed (V i) := (closed i).preimage f.continuous
  have face i : b.face i = ((a.app Cube.empty).hom : _ → _) ⁻¹' V i := by
    rw [faces, ← hf]; rfl
  -- Choose scale
  have cover := eventually_avoid p (a.app Cube.empty) _
    (isClosed_iUnion_of_finite cl).isOpen_compl fun x hx hbad => by
      obtain ⟨i, hi⟩ := b.cover x hx
      rw [face] at hi
      exact hbad (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have boundary (i : α) := eventually_avoid p (a.app (.one i)) _
    ((cl 0).preimage (Y.map (Cube.stop (.one i))).hom.continuous).isOpen_compl
    fun x hx hbad => by
      have hgood := b.boundary i hx
      rw [face] at hgood
      apply hbad
      change ((a.app (.one i)).hom ≫ (Y.map (Cube.stop (.one i))).hom) x ∈ V 0
      rw [← a.naturality]
      exact hgood
  obtain ⟨n, shape, hcov, hbd⟩ :=
    ((eventually_shape p d hz ho).and (cover.and (eventually_all.mpr boundary))).exists
  refine ⟨coeffN p n, by exact_mod_cast coeffN_ne p n, shape, ?_⟩
  intro g hg G c dvd
  -- Second model
  have projG i : IsProjective (G.obj i).π :=
    IsProjective.of_isPullback (c.app i).pb (proj i)
  let e := (c.comp a).cast (square p n g hg)
  obtain ⟨W, a', r', hW, dom, agree, hw, nat⟩ :=
    SFT.exists_projective_model_over G projG (Sp.map (scale p)) (Sp.map (changeParam p n))
      Y hY (fun i => (e.app i).hom) (fun i => (e.app i).pb.w)
  have hd i : DenseRat (W.obj i) := by
    have : QuasiCompact (a'.app i).hom :=
      MorphismProperty.of_isPullback (a'.app i).pb.flip (by infer_instance)
    exact denseRat p (a'.app i)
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
  refine ⟨⟨W, hW, a', bw, ?_⟩⟩
  apply Beacon.ext
  funext i
  rw [baseChange_face, baseChange_face, face]
  change (((a'.app Cube.empty).hom ≫ r' Cube.empty) : _ → _) ⁻¹' V i = _
  rw [agree]
  rfl

end Rescale

public theorem RescaleTheorem.assemblyStep : RescaleTheorem := Rescale.main

end OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon
