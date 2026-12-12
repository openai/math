module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import OAI.NumberTheory.Transcendence.Deep.Leading.Extract
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticAlgebra
import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
import OAI.NumberTheory.Transcendence.MixedTate.AV.XRegular
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Log.Open
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotEval
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass


/-!
## Part 1. Differential reduction on the affine coordinate_equation

Modified adaptation, including code, from
`Seven/TatePlus/Marlin/` (`Chart`, `Restrict`, also `Spec`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

open Modularity AlgebraicGeometry CategoryTheory
open Geo LogFam Cell

variable {K : Type} [Field K]
variable (s : ShortWeierstrassModel K)

section
local instance smoothU : Smooth (U s).π := by
  rw [← (j s).over]
  infer_instance

private lemma relativeDimension_eq_one (x) : (U s).π.rdim x = 1 := by
  rw [← (j s).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, s.ellipticCurve.rdim]

open WeierstrassCurve.Affine

variable {T : Type} [CommRing T]

private lemma equation_iff_short (u : K →+* T) (a b : T) :
    (s.ellipticCurve.map u).toAffine.Equation a b ↔ b ^ 2 = a ^ 3 - u s.a * a + u s.b := by
  simp [equation_iff, ShortWeierstrassModel.ellipticCurve, EC.map, sub_eq_add_neg]

private lemma coordinate_equation : y s ^ 2 = x s ^ 3 - c s * x s + k s s.b := by
  have h := congrArg (iso s) ((equation_iff_short s (incl s) _ _).mp (EC.Chart.equation s.ellipticCurve))
  simpa only [map_pow, map_add, map_sub, map_mul, iso_inc] using! h

private lemma jacobian_not_both_zero [Nontrivial T] (v : C s →+* T) :
    v (q s) ≠ 0 ∨ v (p s) ≠ 0 := by
  have h := congrArg v (coordinate_equation s)
  rw [map_pow, map_add, map_sub, map_pow, map_mul] at h
  have h' := (equation_iff_short s (v.comp (k s)) _ _).mpr h
  rw [equation_iff_nonsingular, nonsingular_iff'] at h'
  rcases h'.2 with Q | P
  · left
    rw [← neg_ne_zero, q, map_sub, map_mul, map_ofNat]
    simpa [c, ShortWeierstrassModel.ellipticCurve, EC.map, sub_eq_add_neg] using Q
  · right
    rw [p, map_mul, map_ofNat]
    simpa [ShortWeierstrassModel.ellipticCurve, EC.map] using P

private lemma isCoprime_partials : IsCoprime (p s) (q s) := by
  let I := Ideal.span {p s, q s}
  apply Ideal.mem_span_pair.mp
  change 1 ∈ I
  by_contra h
  have : Nontrivial ((C s) ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun e => h (e.symm ▸ Submodule.mem_top))
  rcases jacobian_not_both_zero s (Ideal.Quotient.mk I) with hq | hp
  · exact hq (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  · exact hp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))

private lemma lift (u : K →+* T) (a b : T)
    (h : b ^ 2 = a ^ 3 - u s.a * a + u s.b) :
    ∃ v : C s →+* T, v.comp (k s) = u ∧ v (x s) = a ∧ v (y s) = b := by
  obtain ⟨w, rfl, rfl, rfl⟩ := EC.Chart.exists_map s.ellipticCurve u a b ((equation_iff_short s u a b).mpr h)
  refine ⟨w.comp (iso s).symm.toRingHom,
    RingHom.ext (fun a => ?_), by simp [x], by simp [y]⟩
  simp [← iso_inc]

private lemma ext {u v : C s →+* T} (hk : u.comp (k s) = v.comp (k s))
    (hx : u (x s) = v (x s)) (hy : u (y s) = v (y s)) : u = v := by
  have : u.comp (iso s).toRingHom = v.comp (iso s).toRingHom := by
    apply EC.Chart.ring_ext s.ellipticCurve _ hx hy
    exact RingHom.ext fun a => by
      change u (iso s (incl s a)) = v (iso s (incl s a))
      rw [iso_inc]
      exact DFunLike.congr_fun hk a
  exact RingHom.ext fun a => by
    obtain ⟨b, rfl⟩ := (iso s).surjective a
    exact DFunLike.congr_fun this b

abbrev G := s.ellipticCurve.agp

open Polynomial in
private lemma unit_A (z : A s) (h : IsUnit z) : ∃ a, z = incl s a := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have e := degree_eq_zero_of_isUnit (h.map (Algebra.norm (Polynomial K)))
  rw [CoordinateRing.degree_norm_smul_basis] at e
  have hq : q = 0 := by
    by_contra hq
    have := (le_max_right ..).trans_eq e
    rw [degree_eq_natDegree hq] at this
    exact absurd this (by norm_cast)
  have hp : p.degree ≤ 0 := by
    have := (le_max_left ..).trans_eq e
    by_cases h : p = 0
    · simp [h]
    rw [degree_eq_natDegree h] at this ⊢
    rw [two_smul] at this
    norm_cast at this ⊢
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_degree_le_zero hp, hq, zero_smul, add_zero, Algebra.smul_def, mul_one]
  rfl

local instance : Nontrivial (C s) := (iso s).injective.nontrivial

private lemma unit (z : C s) (h : IsUnit z) : ∃ a, z = k s a ∧ a ≠ 0 := by
  obtain ⟨a,e⟩ := unit_A s _ (h.map (iso s).symm)
  have : z = k s a := by rw [← iso_inc, ← e, RingEquiv.apply_symm_apply]
  exact ⟨a, this, fun ha => h.ne_zero (by rw [this, ha, map_zero])⟩

/-! ## Coordinate differential reduction -/

local instance algC : Algebra K (C s) := (k s).toAlgebra

private lemma vector :
    ∃ v : Derivation K (C s) (C s), v (x s) = p s ∧ v (y s) = q s := by
  let a : DualNumber (C s) := ⟨x s, p s⟩
  let b : DualNumber (C s) := ⟨y s, q s⟩
  let u := (algebraMap (C s) (DualNumber (C s))).comp (k s)
  obtain ⟨g,h,hx,hy⟩ := lift s u a b (by
    rw [pow_succ a 2, sq, sq]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add]
      simpa [a,b,u,c, sq, pow_succ] using coordinate_equation s
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_mul]
      simp [a,b,u,c,p,q]
      ring)
  have e : (DualNumber.red _).comp g = RingHom.id (C s) := by
    apply ext s
    · rw [RingHom.comp_assoc, h]
      exact RingHom.ext fun z => DualNumber.red_algebraMap _
    · rw [RingHom.comp_apply, hx]; rfl
    · rw [RingHom.comp_apply, hy]; rfl
  obtain ⟨v,rfl⟩ := RingHom.Tangent.exists_dualHom (f := k s) g e h
  exact ⟨RingHom.Tangent.derivationEquiv K _ _ v,
    congrArg TrivSqZeroExt.snd hx, congrArg TrivSqZeroExt.snd hy⟩

private lemma gen (S : Subalgebra K (C s)) (hx : x s ∈ S) (hy : y s ∈ S) (z : C s) :
    z ∈ S := by
  let : Algebra K S := Subalgebra.algebra _
  obtain ⟨w,h,x',y'⟩ := lift s (algebraMap K S) ⟨_,hx⟩ ⟨_,hy⟩
    (Subtype.ext (coordinate_equation s))
  have e : S.val.toRingHom.comp w = RingHom.id _ := by
    apply ext s
    · rw [RingHom.comp_assoc,h]
      rfl
    · rw [RingHom.comp_apply,x']; rfl
    · rw [RingHom.comp_apply,y']; rfl
  rw [← RingHom.id_apply z, ← e]
  exact (w z).prop

private lemma gen_xy (z : C s) : z ∈ Algebra.adjoin K ({x s,y s} : Set (C s)) :=
  gen s _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)) z

private lemma gen_xp [CharZero K] (z : C s) : z ∈ Algebra.adjoin K ({x s,p s} : Set (C s)) := by
  apply gen s _ (Algebra.subset_adjoin (by simp))
  have e : y s = (2 : K)⁻¹ • p s := by
    rw [p, ← map_ofNat (algebraMap K (C s)), ← Algebra.smul_def,
      inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  rw [e]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _

open MixedTate.Elliptic.Coinvariants

private lemma laws (v : Derivation K (C s) (C s))
    (hx : v (x s) = p s) (hy : v (y s) = q s) :
    Laws v (-(2 * s.a)) (4 * s.b) (x s) (p s) := by
  have e : algebraMap K (C s) = k s := rfl
  constructor
  · rw [p, mul_pow, coordinate_equation, c, e, map_neg, map_mul, map_mul, map_ofNat, map_ofNat]
    ring
  · exact hx
  · rw [p, v.leibniz, hy, show v 2 = 0 by rw [← map_ofNat (algebraMap K (C s)), v.map_algebraMap],
      smul_zero, smul_eq_mul,
      q, c, e, map_neg, map_mul, map_ofNat]
    ring

/-! ## The normalized differential -/

abbrev Ω := (D s).Omega
abbrev d := (D s).dx

private lemma d_mul (a b : C s) : d s (a*b) = a • d s b + b • d s a := Diff.dx_mul ..

private lemma d_k (a : K) : d s (k s a) = 0 := Diff.over_dx ..

private lemma cross : p s • d s (y s) = q s • d s (x s) := by
  calc
    _ = d s (y s ^ 2) := by rw [p,sq,d_mul]; module
    _ = _ := by
      rw [coordinate_equation, map_add, map_sub, pow_succ (x s) 2, sq,
        d_mul, d_mul, d_mul, q, c, d_k, d_k]
      module

private lemma exists_affineDifferential :
    ∃ w : Ω s, d s (x s) = p s • w ∧ d s (y s) = q s • w := by
  obtain ⟨a,b,h⟩ := isCoprime_partials s
  refine ⟨a • d s (x s) + b • d s (y s), ?_, ?_⟩
  · rw [smul_add, smul_comm (p s) b, cross, smul_comm (p s) a,
      ← mul_smul, ← mul_smul, ← add_smul, h, one_smul]
  · rw [smul_add, smul_comm (q s) a, ← cross, smul_comm (q s) b,
      ← mul_smul, ← mul_smul, ← add_smul, h, one_smul]

private def affineDifferential := (exists_affineDifferential s).choose
private lemma dx : d s (x s) = p s • affineDifferential s := (exists_affineDifferential s).choose_spec.1
private lemma dy : d s (y s) = q s • affineDifferential s := (exists_affineDifferential s).choose_spec.2

private lemma d_eq (v : Derivation K (C s) (C s))
    (hx : v (x s) = p s) (hy : v (y s) = q s) (z : C s) :
    d s z = v z • affineDifferential s := by
  induction gen_xy s z using Algebra.adjoin_induction with
  | mem z h =>
    rcases h with rfl | h
    · rw [hx, dx]
    · rw [show z = y s from h, hy, dy]
  | algebraMap a =>
    rw [v.map_algebraMap, zero_smul]
    exact d_k ..
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_smul]
  | mul a b _ _ ha hb =>
    rw [d_mul, ha, hb, v.leibniz, smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul]

private lemma exists_affineDifferential_smul (w : Ω s) : ∃ z : C s, w = z • affineDifferential s := by
  obtain ⟨v,hx,hy⟩ := vector s
  refine Diff.triv_induction w (fun a => ⟨_, d_eq s v hx hy a⟩) ?_ ?_
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_, (add_smul ..).symm⟩
  · rintro a _ ⟨b,rfl⟩
    exact ⟨_, (mul_smul ..).symm⟩

private def affineOneForm : W s := (D s).gen (affineDifferential s)

private lemma exists_affineOneForm_smul (w : W s) : ∃ z : C s, w = z • affineOneForm s := by
  obtain ⟨w,rfl⟩ := (D s).gen.surjective w
  obtain ⟨z,rfl⟩ := exists_affineDifferential_smul s w
  exact ⟨_, map_smul ..⟩

private lemma dx_one_eq : (D s).dx₁ (x s) = p s • affineOneForm s := by
  change (D s).gen (d s (x s)) = _
  rw [dx, map_smul]; rfl

private lemma dy_one_eq : (D s).dx₁ (y s) = q s • affineOneForm s := by
  change (D s).gen (d s (y s)) = _
  rw [dy, map_smul]; rfl

private lemma oneForm_eq_normalized_add_exact [CharZero K] (w : W s) : ∃ (a b : K) (f : C s),
    w = k s a • affineOneForm s + k s b • x s • affineOneForm s + (D s).dx₁ f := by
  obtain ⟨z,rfl⟩ := exists_affineOneForm_smul s w
  obtain ⟨v,hx,hy⟩ := vector s
  obtain ⟨a,b,f,rfl⟩ := reduce (laws s v hx hy) (gen_xp s z)
  refine ⟨a,-b,f,?_⟩
  have : (D s).dx₁ f = v f • affineOneForm s := by
    change (D s).gen (d s f) = _
    rw [d_eq s v hx hy, map_smul]; rfl
  rw [this, map_neg, neg_smul, add_smul, sub_smul, mul_smul, sub_eq_add_neg]
  rfl

end

attribute [local instance] smoothU

open Opposite Module Function

abbrev pull {X Y : SchFT K} (f : X ⟶ Y) : (forms Y).E 1 →+ (forms X).E 1 :=
  ((NΓ K).map f.op).f 1

/-! ## Divisibility by the invariant form on an affine open -/

abbrev fam (X : SchFT K) := (ofSFT _).obj X
abbrev stalk (X : SchFT K) (z : X.X) := (fam X).diff.stalk z
abbrev fiber (X : SchFT K) (z : X.X) := (stalk X z).cdga.Piece 1

variable {X Y : SchFT K}

/-- Germ evaluation. -/
private def atStalk (w : (forms X).E 1) (z : X.X) : fiber X z :=
  w.app z ()

private lemma at_smul (r : R X) (w : (diff X).cdga.Piece 1) (z) :
    atStalk (ingo X (r • w)) z = X.X.germOs ⊤ z trivial r • atStalk (ingo X w) z := by
  have e : (fam X).globalCoord.stalk z ⟨trivial⟩ r = _ :=
    (fam X).globalCoord_coords r z
  erw [← e]
  exact (((fam X).globalCoord.allows z ⟨trivial⟩).pieceMap 1).map_smulₛₗ r w

private def move (f : X ⟶ Y) (z : X.X) :
    fiber Y (f.hom z) →ₛₗ[f.hom.mapOs z] fiber X z :=
  ((((ofSFT _).map f).allows z).pieceMap 1)

private lemma at_pull (f : X ⟶ Y) (w : (forms Y).E 1) (z) :
    atStalk (pull f w) z = move f z (atStalk w (f.hom z)) := rfl

private lemma bijective_move (f : X ⟶ Y) [IsOpenImmersion f.hom] (z) :
    Bijective (move f z) := naive_bijective_stalk_open f z 1

/-- If all germ evaluations are primitive, pulling back to an open chart and
finding a common factor forces the factor to be a unit. -/
private lemma common_factor (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (w : (forms Y).E 1)
    (hw : ∀ y, ∃ L : Dual (Y.X.Os y) (fiber Y y), L (atStalk w y) = 1)
    (u : (diff X).cdga.Piece 1) (r : R X) (hr : pull f w = ingo X (r • u)) :
    IsUnit r := by
  apply X.X.toRingedSpace.isUnit_of_isUnit_germ
  intro z _
  obtain ⟨L,hL⟩ := hw (f.hom z)
  have bij : Bijective (f.hom.mapOs z) :=
    ConcreteCategory.bijective_of_isIso (f.hom.stalkMap z)
  obtain ⟨a,ha⟩ := bij.2 (X.X.germOs ⊤ z trivial r)
  obtain ⟨b,hb⟩ := (bijective_move f z).2 (atStalk (ingo X u) z)
  have e : atStalk w (f.hom z) = a • b := by
    apply (bijective_move f z).1
    rw [← at_pull, hr, at_smul, LinearMap.map_smulₛₗ, ha, hb]
  rw [e, map_smul, smul_eq_mul] at hL
  change IsUnit (X.X.germOs ⊤ z trivial r)
  rw [← ha]
  exact (IsUnit.of_mul_eq_one _ hL).map _

private lemma primitive_invariant (G : AGp (Sp K))
    (ℓ : Dual K G.ratLie) (v : G.ratLie) (hv : ℓ v = 1) (y : G.alg.X) :
    ∃ L : Dual (G.alg.X.Os y) (fiber G.alg y),
      L (atStalk (G.invariantForm ℓ) y) = 1 := by
  obtain ⟨L,hL⟩ := AGp.Invariant.exists_func G y v
  have e : atStalk (G.invariantForm ℓ) y =
      (stalk G.alg y).gen (AGp.Invariant.gen G y ℓ) := by
    ext : 1
    exact (congrFun (G.rawVal_invariantForm ℓ) y).trans (AGp.Invariant.raw_gen G y ℓ)
  refine ⟨L.comp (stalk G.alg y).gen.symm.toLinearMap, ?_⟩
  change L ((stalk G.alg y).gen.symm _) = 1
  rw [e, LinearEquiv.symm_apply_apply, hL, hv, map_one]

private lemma pull_smul (f : X ⟶ Y) (a : K) (w : (forms Y).E 1) :
    pull f (a • w) = a • pull f w :=
  Cx.ScalarF.linear (P := NΓ K) f.op 1 a w

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

/-! ## Normalizing the invariant form -/

abbrev lieDual := Dual K (G s).ratLie
abbrev invForm := (G s).invariantForm
abbrev form0 := ingo (U s) (affineOneForm s)
abbrev form1 := ingo (U s) (-(x s • affineOneForm s))

private lemma exists_inv : ∃ ℓ : lieDual s, ℓ ≠ 0 ∧
    pull (j s) (invForm s ℓ) = form0 s := by
  let b := finBasisOfFinrankEq K (G s).ratLie s.ellipticCurve.dim_agp
  let ℓ := b.coord 0
  have hv : ℓ (b 0) = 1 := by simp [ℓ]
  have ne : ℓ ≠ 0 := fun h => zero_ne_one (by simpa only [h, LinearMap.zero_apply] using hv)
  obtain ⟨w,hw⟩ := (toNΓ_bijective (U s) 1).surjective (pull (j s) (invForm s ℓ))
  obtain ⟨r,rfl⟩ := exists_affineOneForm_smul s w
  obtain ⟨a,rfl,ha⟩ := unit s r (common_factor (j s) _
    (primitive_invariant _ ℓ _ hv) _ _ hw.symm)
  refine ⟨a⁻¹ • ℓ, smul_ne_zero (inv_ne_zero ha) ne, ?_⟩
  rw [map_smul, pull_smul, ← hw, toNΓ_smul, inv_smul_smul₀ ha]

private def ell := (exists_inv s).choose
private lemma ell_ne : ell s ≠ 0 := (exists_inv s).choose_spec.1
abbrev inv := invForm s (ell s)

private lemma pull_inv : pull (j s) (inv s) = form0 s := (exists_inv s).choose_spec.2

private lemma cycle_inv [CharZero K] : (forms s.ellipticCurve.scheme).Cycle (inv s) :=
  (G s).cycle_invariantForm _

/-! ## HD calculation -/

private lemma closed (w : (forms (U s)).E 1) : (forms (U s)).Cycle w :=
  (NΓ_subsingleton_high _ (fun z => by rw [relativeDimension_eq_one]; decide)).allEq _ _

abbrev cls0 := clas (form0 s)
abbrev cls1 := clas (form1 s)

private lemma action_inv [CharZero K] : action s (clas (inv s)) = cls0 s := by
  rw [action, clas, SFT.pullD_formsD, Cx.Hom.H_cl _ (cycle_inv s)]
  rw [← pull, pull_inv]

private lemma clas_zero (f : C s) : clas (ingo (U s) ((D s).dx₁ f)) = 0 := by
  have e : (D s).dx₁ f = (D s).cdga.cx.d (show (0:ℤ) + 1 = 1 from rfl) ((D s).base f) :=
    ((D s).diff_base f).symm
  rw [clas, ingo, e, ← Cx.Hom.comm, Cx.cl_d, map_zero]

private lemma exists_affineRepresentative (σ : K →+* ℂ) [DRComparison] (z : H (U s)) :
    ∃ w : W s, clas (ingo (U s) w) = z := by
  obtain ⟨t,rfl⟩ := (fromForms_bijective (single (U s)) σ
    (fun _ => inferInstanceAs (Smooth (U s).π))
    (fun _ => inferInstanceAs (IsAffine (U s).X)) 1).2 z
  rw [SFT.fromForms_eq_formsD]
  generalize Cx.Hom.H _ _ t = y
  obtain ⟨w,-,rfl⟩ := Cx.cl_surj y
  obtain ⟨w,rfl⟩ := (toNΓ_bijective (U s) 1).2 w
  exact ⟨_,rfl⟩

private lemma clas_add (u v : W s) :
    clas (ingo (U s) (u+v)) = clas (ingo (U s) u) + clas (ingo (U s) v) := by
  unfold clas
  rw [map_add, Cx.cl_add (closed s _) (closed s _), map_add]

private lemma clas_smul (a : K) (u : W s) :
    clas (ingo (U s) (k s a • u)) = a • clas (ingo (U s) u) := by
  unfold clas
  rw [ingo, toNΓ_smul, Cx.cl_smul _ (closed s _), map_smul]

private lemma exists_normalized_span (σ : K →+* ℂ) [DRComparison] (z : H (U s)) :
    ∃ a b : K, z = a • cls0 s + b • cls1 s := by
  have : CharZero K := σ.charZero
  obtain ⟨w,rfl⟩ := exists_affineRepresentative s σ z
  obtain ⟨a,b,f,rfl⟩ := oneForm_eq_normalized_add_exact s w
  refine ⟨a,-b, ?_⟩
  rw [clas_add, clas_zero, add_zero, clas_add, clas_smul]
  congr 1
  change _ = -b • clas (ingo (U s) (-(x s • affineOneForm s)))
  rw [← clas_smul, map_neg, neg_smul, smul_neg, neg_neg]

end OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

/-!
## Part 2. Integrating along exists_straight_period_path lines off a lattice

Follows `Geo.Analytic.PlotEval` and `PeriodIntegration`, cf. also
`Curves.Dlog` and `Seven.GammaP.Dyestuff` (including adaptation).
Frame steps below adapt code from `Seven.TatePlus.Marlin.Frame`,
including a copy of `exists_two_basis_dual` (avoids larger build dependency).
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame

attribute [local instance] smoothU

open Geo Analytic Cell Betti
open AlgebraicGeometry
open MixedTate.Elliptic
open scoped PeriodPair

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.toForm

variable {K : Type} [Field K] (s : ShortWeierstrassModel K) (σ : K →+* ℂ)

abbrev An (X : SchFT K) := X.pt (Sp.pt σ)
abbrev ev {X : SchFT K} (t : An σ X) := t.val.evalΓ

private lemma ev_coeff {X : SchFT K} (t : An σ X) :
    (ev σ t).comp (coeff X) = σ := RingHom.ext fun a => by
  rw [RingHom.comp_apply, ev, coeff, Scheme.pt.evalΓ_adj, t.prop]
  simp

/-! ## Evaluating along plots -/

section
variable {X : SchFT K} {f : ℝ → An σ X} {t : ℝ}

abbrev Density (f : ℝ → An σ X) (t : ℝ) (w : (diff X).cdga.Piece 1) : ℂ :=
  Ext.eval (fun _ : Fin 1 => (1 : ℝ)) ((asForm σ (ingo X w)).eval f t)

private lemma germ_smul (r : R X) (w : (diff X).cdga.Piece 1) (z) :
    algFormGerm (ingo X (r • w)) z =
      X.X.germOs ⊤ z trivial r • algFormGerm (ingo X w) z :=
  congrArg (fun x : fiber X z => x.1) (at_smul r w z)

private lemma germ_dx (r : R X) (z) :
    algFormGerm (ingo X ((diff X).dx₁ r)) z =
      (algDiffStalk z).Dx (X.X.germOs ⊤ z trivial r) := by
  have e : (fam X).globalCoord.stalk z ⟨trivial⟩ r = _ :=
    (fam X).globalCoord_coords r z
  erw [← e]
  exact ((fam X).globalCoord.allows z ⟨trivial⟩).map_Dx r

private lemma Density_smul (hf : SmoothAt f t) (r : R X) (w : (diff X).cdga.Piece 1) :
    Density σ f t (r • w) = ev σ (f t) r * Density σ f t w := by
  unfold Density
  rw [eval_asForm σ hf rfl, germ_smul, plotEval_smul, Scheme.pt.evalOs_germOs_top,
    ← eval_asForm, map_smul]
  rfl

private lemma Density_dx (hf : SmoothAt f t) (r : R X) :
    Density σ f t ((diff X).dx₁ r) = deriv (fun u => ev σ (f u) r) t := by
  have mem : (f t).val.support ∈ (⊤ : X.X.Opens) := trivial
  rw [Density, eval_asForm σ hf rfl, germ_dx, ← X.X.rawOf_apply r mem,
    plotEval_Dx σ hf rfl (X.X.regOn_rawOf ⊤ r _ trivial), Ext.eval_ι, fderiv_apply_one_eq_deriv]
  simp only [Scheme.pt.eval_rawOf_top, ev]

end

/-! ## Analytification of the affine coordinate_equation -/

private lemma exists_pt (a b : ℂ) (h : b ^ 2 = a ^ 3 - σ s.a * a + σ s.b) :
    ∃ t : An σ (U s), ev σ t (x s) = a ∧ ev σ t (y s) = b := by
  obtain ⟨v,hv,ha,hb⟩ := lift s σ a b h
  let z := Sp.pt (v.comp (iso s).toRingHom)
  have he : z.evalΓ = v := RingHom.ext fun r => by
    obtain ⟨r,rfl⟩ := (iso s).surjective r
    change z.evalΓ (Sp.global r) = _
    simp [z]; rfl
  have hπ : (U s).π.pt z = Sp.pt σ := by
    apply Sp.ptEquiv.injective
    ext u
    change ((U s).π.pt z).toRingHom u = (Sp.pt σ).toRingHom u
    calc
      _ = z.evalΓ (k s u) := (Scheme.pt.evalΓ_adj
        (show (U s).X.pt ℂ from z) (U s).π u).symm
      _ = v (k s u) := DFunLike.congr_fun he (k s u)
      _ = σ u := DFunLike.congr_fun hv u
      _ = _ := by simp
  exact ⟨⟨z,hπ⟩,(DFunLike.congr_fun he (x s)).trans ha, (DFunLike.congr_fun he (y s)).trans hb⟩

private lemma pt_ext {t u : An σ (U s)}
    (hx : ev σ t (x s) = ev σ u (x s))
    (hy : ev σ t (y s) = ev σ u (y s)) :
    t = u := by
  have he := ext s ((ev_coeff σ t).trans (ev_coeff σ u).symm) hx hy
  apply Subtype.ext
  apply Sp.ptEquiv.injective
  apply RingHom.ext
  intro r
  change (show (Sp (A s)).pt ℂ from t.val).toRingHom r =
    (show (Sp (A s)).pt ℂ from u.val).toRingHom r
  rw [← Scheme.pt.evalΓ_global, ← Scheme.pt.evalΓ_global]
  exact DFunLike.congr_fun he (iso s r)

attribute [local instance] algC

private lemma smooth_pt (f : ℝ → An σ (U s))
    (hx : ∀ t, SmoothAt (fun u => ev σ (f u) (x s)) t)
    (hy : ∀ t, SmoothAt (fun u => ev σ (f u) (y s)) t) (t) :
    SmoothAt f t := by
  have all (r : C s) (t) : SmoothAt (fun u => ev σ (f u) r) t := by
    induction gen_xy s r using Algebra.adjoin_induction with
    | mem r h =>
      rcases h with rfl | h
      · exact hx t
      · rw [show r = y s from h]
        exact hy t
    | algebraMap a =>
      rw [show (fun u => ev σ (f u) (algebraMap _ _ a)) = fun _ => σ a from
        funext fun _ => DFunLike.congr_fun (ev_coeff σ _) a]
      exact regAt_const
    | add a b _ _ ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul a b _ _ ha hb =>
      simp only [map_mul]
      exact ha.mul hb
  apply regAt_subtype.mpr
  apply Sp.regAt_point_iff.mpr
  apply regAt_pi'.mpr
  exact Filter.Eventually.of_forall fun t r => by
    convert all (iso s r) t using 1
    funext u
    exact (Scheme.pt.evalΓ_global (show (Sp (A s)).pt ℂ from (f u).val) r).symm

/-! ## Straight lines -/

abbrev line (z w : ℂ) (t : ℝ) : ℂ := z + t * w

private lemma line_deriv (z w : ℂ) (t : ℝ) : HasDerivAt (line z w) w t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add z

private lemma line_smooth (z w : ℂ) (t : ℝ) : SmoothAt (line z w) t :=
  smoothAt_of_contDiff (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))

private lemma avoids (L : _root_.PeriodPair) (w : ℂ) (hw : w ≠ 0) :
    ∃ z, ∀ t, line z w t ∉ L.lattice := by
  have h : Set.Countable (L.lattice : Set ℂ) := inferInstanceAs (Countable L.lattice)
  obtain ⟨b,hb⟩ := ((h.image (fun u => (u / w).im)).dense_compl ℝ).nonempty
  exact ⟨⟨0,b⟩ * w, fun t ht => hb ⟨_, ht, by simp [line, add_div, hw]⟩⟩

private lemma analytic_smooth {p : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ p z) : SmoothAt p z :=
  smoothAt_iff.mpr <| h.eventually_analyticAt.mono fun _ h =>
    h.contDiffAt.restrict_scalars ℝ

variable {s σ} {L : _root_.PeriodPair}

/-- Curves in the affine chart, with computed periods. -/
private lemma exists_straight_period_path (h : MatchesLattice s σ L) (Z) (hZ : PrimitiveWP L Z) (w : L.lattice)
    (z) (hz : ∀ t, line z w t ∉ L.lattice) :
    ∃ f : ℝ → An σ (U s), (∀ t, SmoothAt f t) ∧ f 1 = f 0 ∧
      (∫ t in 0..1, Density σ f t (affineOneForm s)) = (w : ℂ) ∧
      (∫ t in 0..1, Density σ f t (-(x s • affineOneForm s))) = Z (z + w) - Z z := by
  choose f hx hy using fun t => exists_pt s σ (℘[L] (line z w t)) (℘'[L] (line z w t) / 2)
    (by
      rw [div_pow, L.derivWeierstrassP_sq _ (hz _), h.1, h.2]
      ring)
  have hs := smooth_pt s σ f
    (by
      simp only [hx]
      exact fun t => (analytic_smooth (ana_X (hz t))).comp (line_smooth z w t))
    (by
      simp only [hy]
      exact fun t => (analytic_smooth ((ana_Y (hz t)).div_const (c := 2))).comp (line_smooth z w t))
  have hd (t) : Density σ f t (affineOneForm s) = (w : ℂ) := by
    rcases jacobian_not_both_zero s (ev σ (f t)) with hq | hp
    · apply mul_left_cancel₀ hq
      rw [← Density_smul _ (hs t), ← dy_one_eq, Density_dx _ (hs t)]
      simp only [hy]
      refine (((deriv_Y (hz t)).comp t (line_deriv z w t)).div_const 2).deriv.trans ?_
      rw [h.1, q, map_sub, map_mul, map_ofNat, map_pow, hx,
        show ev σ (f t) (c s) = σ s.a from DFunLike.congr_fun (ev_coeff σ _) s.a]
      ring
    · apply mul_left_cancel₀ hp
      rw [← Density_smul _ (hs t), ← dx_one_eq, Density_dx _ (hs t)]
      simp only [hx]
      refine ((deriv_X (hz t)).comp t (line_deriv z w t)).deriv.trans ?_
      rw [p, map_mul, map_ofNat, hy]
      ring
  refine ⟨f, hs, pt_ext s σ (by simp [hx, line]) (by simp [hy, line]), by simp [hd], ?_⟩
  have hd₁ (t) : Density σ f t (-(x s • affineOneForm s)) = -℘[L] (line z w t) * w := by
    rw [← neg_smul, Density_smul _ (hs t), map_neg, hx, hd]
  simp only [hd₁]
  have cont : Continuous (fun t => -℘[L] (line z w t) * (w : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((ana_X (hz t)).continuousAt.comp (line_deriv z w t).continuousAt).neg.mul continuousAt_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hZ _ (hz t)).comp t (line_deriv z w t)) (cont.intervalIntegrable _ _)]
  simp [line]

/-! ## Read periods on rational cycles -/

abbrev Loop (s : ShortWeierstrassModel K) (σ : K →+* ℂ) := (p : An σ (U s)) × Path p p
abbrev affine (s : ShortWeierstrassModel K) := single (U s)
abbrev inclMap (s : ShortWeierstrassModel K) := singleMap (j s)

private def evaluateLoop (ℓ : Loop s σ) (R : Type) [Field R] : (affine s).HB (Sp.pt σ) R 1 →ₗ[R] R where
  toFun x := loopValue ℓ.2 (singleB (Sp.pt σ) R 1 _ x)
  map_add' := by intros; simp only [map_add]
  map_smul' := by intros; simp only [map_smul, loopValue_smul, RingHom.id_apply]

private lemma exists_loop_with_periods [QuasiTheory] [Comparison] (h : MatchesLattice s σ L)
    {η} (hη : Quasis L η) (i : Fin 2) :
    ∃ ℓ : Loop s σ,
      evaluateLoop ℓ ℂ ((affine s).period σ 1 (cls0 s)) = L.basis i ∧
      evaluateLoop ℓ ℂ ((affine s).period σ 1 (cls1 s)) = η i := by
  obtain ⟨Z,hZ⟩ := QuasiTheory.primitive L
  have hw : L.basis i ∈ L.lattice := by
    fin_cases i <;> simp [L.ω₁_mem_lattice, L.ω₂_mem_lattice]
  obtain ⟨z,hz⟩ := avoids L _ (L.basis.ne_zero i)
  obtain ⟨f,hs,he,h0,h1⟩ := exists_straight_period_path h Z hZ ⟨_,hw⟩ z hz
  have ez : Z (z + L.basis i) = Z z + η i := by
    obtain ⟨ha,hb⟩ := hη Z hZ z (by simpa [line] using hz 0)
    fin_cases i <;> simp [ha,hb]
  let ℓ : Loop s σ := ⟨f 0, {
    toFun := fun t => f t
    continuous_toFun := (continuous_iff_continuousAt.mpr fun t =>
      (hs t).continuousAt).comp continuous_subtype_val
    source' := rfl, target' := he
  }⟩
  have hr (w : W s) :
      evaluateLoop ℓ ℂ ((affine s).period σ 1 (clas (ingo (U s) w))) =
        ∫ t in 0..1, Density σ f t w :=
    loopValue_of_integral (asForm_closed σ (closed s _))
      (restrictSmooth_period_formsD σ (closed s _)) ℓ.2 (fun t _ => hs t) (fun _ => rfl)
  refine ⟨ℓ,(hr _).trans h0, (hr _).trans (h1.trans ?_)⟩
  change Z (z + L.basis i) - Z z = _
  rw [ez, add_sub_cancel_left]

/-! ## Part 3. Choosing bases -/

open Function Module

local notation "B" => Sp.pt σ
local notation "postE" => s.cell.postS (SFT.anFunctor B) 1

abbrev inspectLoop (ℓ : Loop s σ) (R : Type) [Field R] :=
  (evaluateLoop ℓ R).comp (pullB B R 1 (inclMap s))

private lemma inspect_post (ℓ : Loop s σ) {R R' : Type} [Field R] [Field R']
    (f : R →+ R') (z : s.cell.HB B R 1) :
    inspectLoop ℓ R' (postE f z) = f (inspectLoop ℓ R z) := by
  rw [inspectLoop, LinearMap.comp_apply, pullB, ← postS_pullS]
  change loopValue ℓ.2 (singleS (SFT.anFunctor B) R' 1 (U s) ((affine s).postS _ 1 f _)) = _
  rw [singleS_postS]
  exact loopValue_post f ℓ.2 _

private lemma exists_addHom_on_periods (a : Fin 2 → ℚ) (L : _root_.PeriodPair) : ∃ f : ℂ →+ ℚ, ∀ i, f (L.basis i) = a i := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  refine ⟨g.toAddMonoidHom.comp (L.basis.constr ℝ fun i => (a i : ℝ)).toAddMonoidHom, fun i => ?_⟩
  change g ((L.basis.constr ℝ _) _) = _
  rw [Module.Basis.constr_basis]
  exact LinearMap.congr_fun hg _

/-- If M with basis of two elements injects into N, and N is spanned by two
elements, find a new basis mapping to that pair. -/
private lemma exists_two_basis_dual {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    (b : Basis (Fin 2) k M) (f : M →ₗ[k] N) (hf : Injective f)
    (x y : N) (span : ∀ z : N, ∃ a c : k, z = a • x + c • y) :
    ∃ t : Basis (Fin 2) k M, f (t 0) = x ∧ f (t 1) = y := by
  have : FiniteDimensional k M := Finite.of_basis b
  let g : M →ₗ[k] N := b.constr k ![x,y]
  have gx : g (b 0) = x := (b.constr_basis k _ _)
  have gy : g (b 1) = y := (b.constr_basis k _ _)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨a,c,rfl⟩ := span z
    exact ⟨a • b 0 + c • b 1, by rw [map_add, map_smul, map_smul, gx, gy]⟩
  have : FiniteDimensional k N := Module.Finite.of_surjective g hg
  have h := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_surjective hg)
  let p := LinearEquiv.ofBijective g
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr hg, hg⟩
  let q := LinearEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hf⟩
  refine ⟨b.map (p.trans q.symm), ?_, ?_⟩
  · rw [Basis.map_apply]
    exact (q.apply_symm_apply _).trans gx
  · rw [Basis.map_apply]
    exact (q.apply_symm_apply _).trans gy

variable (s σ)

private lemma rank [CharZero K] [AGp.ExpTheory] :
    finrank ℚ (s.cell.HB (Sp.pt σ) ℚ 1) = 2 := by
  have := s.ellipticCurve.av.toGood.connected (Sp.pt σ)
  calc
    _ = _ := ((G s).singlePt (Sp.pt σ) ℚ 1).finrank_eq
    _ = finrank ℚ ((G s).latticeQ (Sp.pt σ)) := AGp.finrank_cohom_one
    _ = 2 := by rw [s.ellipticCurve.av.finrank_latticeQ_dim, s.ellipticCurve.dim_agp, mul_one]

private lemma invariant_range [CharZero K] :
    LinearMap.range (G s).invariantD = K ∙ clas (inv s) := by
  have h0 : (G s).invariantD (ell s) = clas (inv s) := rfl
  refine le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ⟨_, h0⟩)
  rintro _ ⟨w,rfl⟩
  have hr : finrank K (lieDual s) = 1 :=
    Subspace.dual_finrank_eq.trans s.ellipticCurve.dim_agp
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (ell_ne s)).mp hr w
  exact Submodule.mem_span_singleton.mpr ⟨a, (by rw [map_smul, h0])⟩

variable {s σ}

private lemma exists_deRhamFrame [Frames.Existence] [Extraction] [AGp.ExpTheory] [Comparison]
    (hf : Injective (pullB B ℚ 1 (inclMap s))) :
    ∃ d : Basis (Fin 2) K (s.cell.HD 1), s.cell.FD 1 1 = K ∙ d 0 ∧
      action s (d 0) = cls0 s ∧ action s (d 1) = cls1 s := by
  have : CharZero K := σ.charZero
  have h : Injective (action s) := (pullD_injective_iff σ 1 _).mpr hf
  obtain ⟨n,⟨r⟩⟩ := s.cell.exists_frames σ 1
  have hn : n = 2 := by rw [← rank s σ, finrank_eq_card_basis r.b, Fintype.card_fin]
  subst n
  obtain ⟨d,hx,hy⟩ := exists_two_basis_dual r.d (action s) h (cls0 s) (cls1 s) (exists_normalized_span s σ)
  refine ⟨d, ?_, hx, hy⟩
  rw [h (hx.trans (action_inv s).symm)]
  exact (s.ellipticCurve.av.range_invariantD σ).symm.trans (invariant_range s)

private lemma inspect_period [Comparison] (ℓ : Loop s σ) (z : s.cell.HD 1) :
    inspectLoop ℓ ℂ (s.cell.period σ 1 z) =
      evaluateLoop ℓ ℂ ((affine s).period σ 1 (action s z)) := by
  rw [action, period_pullD]; rfl

private lemma exists_bettiFrame [Comparison] [AGp.ExpTheory] (ℓ : Fin 2 → Loop s σ)
    (h : ∀ i, evaluateLoop (ℓ i) ℂ ((affine s).period σ 1 (cls0 s)) = L.basis i) :
    Injective (pullB B ℚ 1 (inclMap s)) ∧
    ∃ b : Basis (Fin 2) ℚ (s.cell.HB B ℚ 1), ∀ i j,
      inspectLoop (ℓ i) ℚ (b j) = if i = j then 1 else 0 := by
  have : CharZero K := σ.charZero
  let F := LinearMap.pi (fun i => inspectLoop (ℓ i) ℚ)
  have surj : Function.Surjective F := by
    intro a
    obtain ⟨f,hf⟩ := exists_addHom_on_periods a L
    refine ⟨postE f (s.cell.period σ 1 (clas (inv s))), ?_⟩
    funext i
    change inspectLoop _ _ _ = _
    rw [inspect_post, inspect_period, action_inv, h, hf]
  have inj : Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [rank, finrank_fintype_fun_eq_card, Fintype.card_fin])).mpr surj
  let e := LinearEquiv.ofBijective F ⟨inj, surj⟩
  refine ⟨fun x y he => inj ?_, (Pi.basisFun ℚ (Fin 2)).map e.symm, ?_⟩
  · exact funext fun _ => congrArg (evaluateLoop _ _) he
  · intro i j
    rw [Basis.map_apply]
    change e _ i = _
    rw [e.apply_symm_apply]
    simp [Pi.single_apply]

private lemma evaluateLoop_eq_periodEntry [Comparison] [Frames.PeriodBC] (ℓ : Loop s σ) (r : s.cell.Frames σ 1 (Fin 2))
    (i : Fin 2) (h : ∀ j, inspectLoop ℓ ℚ (r.b j) = if i = j then 1 else 0) (k : Fin 2) :
    r.period⁻¹ i k = evaluateLoop ℓ ℂ ((affine s).period σ 1 (action s (r.d k))) := by
  have hb (j) : inspectLoop ℓ ℂ (r.bc j) = if i = j then 1 else 0 := by
    rw [Frames.bc, castB_apply, inspect_post, h]
    split <;> simp
  rw [← inspect_period, r.period_d, map_sum]
  simp [hb]

private lemma eq_of_normalized_pullback (hf : Injective (action s))
    (d : Basis (Fin 2) K (s.cell.HD 1)) (hd : IsNormalizedBasis s d)
    (d' : Basis (Fin 2) K (s.cell.HD 1))
    (hx : action s (d' 0) = cls0 s) (hy : action s (d' 1) = cls1 s) :
    d = d' := by
  obtain ⟨w,ew,ew',_,_,e₀,e₁⟩ := hd
  have : w = affineOneForm s := by
    obtain ⟨a,b,e⟩ := isCoprime_partials s
    calc
      w = (a * p s + b * q s) • w := by rw [e, one_smul]
      _ = (a * p s + b * q s) • affineOneForm s := by
        rw [add_smul, add_smul, mul_smul, mul_smul, ← ew, ← ew', dx_one_eq, dy_one_eq,
          ← mul_smul, ← mul_smul]
      _ = _ := by rw [e, one_smul]
  subst w
  ext i
  fin_cases i
  · exact hf (e₀.trans hx.symm)
  · exact hf (e₁.trans hy.symm)

private theorem calibration_of_assumptions [Frames.Existence] [Extraction] [Frames.PeriodBC]
    [AGp.ExpTheory] [Comparison] [QuasiTheory] : EllipticCohomologyCalibration := by
  intro K _ s σ L h η hη
  choose ℓ hω hη' using exists_loop_with_periods h hη
  obtain ⟨hinj,b,hb⟩ := exists_bettiFrame ℓ hω
  obtain ⟨d,hF,h0,h1⟩ := exists_deRhamFrame hinj
  let r : s.cell.Frames σ 1 (Fin 2) := ⟨b,d⟩
  refine ⟨r,⟨affineOneForm s, dx_one_eq s, dy_one_eq s, closed s _, closed s _, h0,h1⟩,
    fun _ hd => eq_of_normalized_pullback ((pullD_injective_iff σ 1 _).mpr hinj) _ hd _ h0 h1, hF,?_⟩
  ext i k
  rw [evaluateLoop_eq_periodEntry (ℓ i) r i (hb i)]
  change evaluateLoop _ _ ((affine s).period σ 1 (action s (d k))) = quasiTable L η k i
  rcases show k = 0 ∨ k = 1 by fin_cases k <;> simp with rfl | rfl
  · rw [h0, hω]; fin_cases i <;> simp [quasiTable]
  · rw [h1, hη']; fin_cases i <;> simp [quasiTable]

/-- IsNormalizedBasis de Rham frames recover the period tables of short Weierstrass curves. -/
public theorem ellipticCohomologyCalibration : EllipticCohomologyCalibration :=
  @calibration_of_assumptions Cell.Frames.Existence.assembled Geo.Extraction.assembled
    Cell.Frames.PeriodBC.assembled AGp.ExpTheory.assembled Geo.Comparison.assembled
    MixedTate.Elliptic.QuasiTheory.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyFrame
