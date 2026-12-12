module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Aura
public import OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate

import OAI.NumberTheory.Transcendence.Geo.Point.Model
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Evaluation from a disc

Given a projective model over a chart and a period evaluation (`Scan`) from
integral model cohomology into the Aura-valued columns on the respective disc,
we

1. check that passage to ordinary de Rham cohomology is localization;
2. thus obtain a period evaluation on the belt, on the ordinary module, extending
   the model evaluation;
3. write this on an affine bundle basis as a matrix;
4. obtain bounds and one-sided pole control on this matrix at Gauss.

To get both sides of pole control, we only have to compare two scans at Gauss.

This file also proves existence of the models for each chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MumfordTate.M PX Polynomial

/-! ### Changing between the disc coordinates -/

variable {S : Stage}

def denom (S : Stage) : Side → ℚ[X]
  | .left => S.C.d
  | .right => X * S.C.d.reverse

variable {d : Side}

lemma Locates.symm {A : Type*} [CommRing A] {x z : A} (h : Locates d x z) : Locates d z x := by
  cases d
  · exact Eq.symm h
  · exact (mul_comm ..).trans h

lemma Locates.denom_unit {A : Type*} [CommRing A] [Algebra ℚ A]
    {x z : A} (h : Locates d x z) :
    IsUnit (aeval z (denom S d)) ↔ IsUnit (aeval x S.C.d) := by
  cases d
  · rw [show x = z from h]
    rfl
  · let : Invertible x := ⟨z, h.symm, h⟩
    have hx : IsUnit x := .of_mul_eq_one z h
    have hz : IsUnit z := .of_mul_eq_one x h.symm
    have e : aeval z S.C.d.reverse * x ^ S.C.d.natDegree = aeval x S.C.d :=
      eval₂_reverse_mul_pow (algebraMap ℚ A) x S.C.d
    rw [denom, map_mul, aeval_X, ← e, IsUnit.mul_iff, IsUnit.mul_iff]
    simp [hz, hx.pow]

lemma of_denom {A : Type} [CommRing A] [Algebra ℚ A]
    (z : A) (hz : IsUnit (aeval z (denom S d))) :
    ∃ x, S.On x ∧ Locates d x z := by
  suffices ∃ x, Locates d x z by
    obtain ⟨x, h⟩ := this
    exact ⟨x, h.denom_unit.mp hz, h⟩
  cases d
  · exact ⟨z, rfl⟩
  · rw [denom, map_mul, aeval_X, IsUnit.mul_iff] at hz
    exact ⟨↑(hz.1.unit⁻¹), hz.1.unit.inv_mul⟩

lemma ord_d_unit (S : Stage) (d : Side) :
    IsUnit ((chartOrd S d).map (denom S d)) := by
  rw [(chartOrd S d).map_eq]
  exact (locates_ord S d).denom_unit.mpr S.on_t

lemma ord_ext {A : Type*} [CommRing A] {i j : S.R →+* A}
    (h : i S.C.line.t = j S.C.line.t) : i = j :=
  IsLocalization.ringHom_ext (Submonoid.powers S.C.line.d) (ring_poly_ext h)

/-! ### Localizations -/

abbrev Localizes {R B : Type*} [CommRing R] [CommRing B]
    (M : Submonoid R) (σ : R →+* B) : Prop :=
  letI := σ.toAlgebra
  IsLocalization M B

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {M : Submonoid R}

private lemma via [Algebra R A] [IsLocalization M A] (σ : R →+* B)
    (hs : ∀ x : M, IsUnit (σ x)) (i : B →+* A) (he : i.comp σ = algebraMap R A)
    (hext : ∀ j : B →+* B, j.comp σ = σ → j = .id _) :
    Localizes M σ := by
  let := σ.toAlgebra
  let j : A →+* B := IsLocalization.lift hs
  have hj : j.comp i = .id _ := hext _ (by
    rw [RingHom.comp_assoc, he]
    exact IsLocalization.lift_comp hs)
  refine (isLocalization_iff ..).mpr ⟨hs, fun x => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := IsLocalization.surj M (i x)
    refine ⟨z, ?_⟩
    have e := congrArg j hz
    rw [map_mul, ← RingHom.comp_apply j, hj, RingHom.id_apply] at e
    dsimp only [j] at e
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at e
    exact e
  · intro x y e
    apply IsLocalization.exists_of_eq (M := M) (S := A)
    rw [← he, RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg i e

lemma Localizes.comp {N : Submonoid A} {σ : R →+* A} {τ : A →+* B}
    (hs : Localizes M σ) (ht : Localizes N τ) :
    ∃ M', Localizes M' (τ.comp σ) := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  let := (τ.comp σ).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : IsLocalization M A := hs
  have : IsLocalization N B := ht
  exact ⟨_, IsLocalization.localization_localization_isLocalization M N B⟩

open AlgebraicGeometry CategoryTheory in
private lemma Localizes.flat_mono {R A : Type} [CommRing R] [CommRing A]
    {M : Submonoid R} {σ : R →+* A} (hs : Localizes M σ) :
    Flat (Sp.map σ) ∧ Mono (Sp.map σ) := by
  let := σ.toAlgebra
  have : IsLocalization M A := hs
  have : IsPreimmersion (Sp.map σ) := IsPreimmersion.of_isLocalization M
  exact ⟨HasRingHomProperty.Spec_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A M)), inferInstance⟩

end

lemma loc_ord (S : Stage) (d : Side) :
    Localizes (Submonoid.powers (denom S d)) (chartOrd S d).map := by
  let A := Localization.Away (denom S d)
  let i := algebraMap ℚ[X] A
  have e : i = (aeval (i X)).toRingHom := ring_poly_ext (aeval_X _).symm
  have he : IsUnit (i (denom S d)) := IsLocalization.Away.algebraMap_isUnit _
  rw [e] at he
  obtain ⟨x, hx, h⟩ := of_denom (S := S) (d := d) (i X) he
  apply via _ _ (S.ev x hx)
  · exact ((h.atPt hx).map_eq (chartOrd S d) hx).trans e.symm
  · intro j hj
    apply ord_ext
    have h' := (locates_ord S d).symm.map j
    rw [← RingHom.comp_apply, hj] at h'
    exact h'.unique (locates_ord S d).symm
  · rintro ⟨_, m, rfl⟩
    simpa using (ord_d_unit S d).pow m

lemma clears_ord (S : Stage) (d : Side) (x : S.R) :
    ∃ (n : ℕ) (q : ℚ[X]),
      (chartOrd S d).map (denom S d) ^ n * x = (chartOrd S d).map q :=
  letI := (chartOrd S d).map.toAlgebra
  (Inversion.iff _).mpr (loc_ord S d) |>.clear x

open scoped nonZeroDivisors in
lemma loc_scale (p : ℕ) [Fact p.Prime] :
    Localizes ((ℤ⁰).map Polynomial.C) (scale p) := by
  let := Polynomial.algebra ℤ ℚ
  have := Polynomial.isLocalization ℤ⁰ ℚ
  have hp : IsUnit (p : ℚ[X]) := by
    rw [← map_natCast (algebraMap ℚ _)]
    exact (NeZero.ne _).isUnit.map _
  let i := eval₂RingHom (algebraMap ℚ ℚ[X]) ((hp.unit⁻¹).val * X)
  have e : scale p X = (p : ℚ[X]) * X := by rw [scale, Beacon.scale_X]; simp
  refine via _ ?_ i (ring_poly_ext ?_) ?_
  · rintro ⟨_, m, hm, rfl⟩
    change IsUnit (scale p (Polynomial.C m))
    rw [scale, Beacon.scale_C]
    exact (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hm)).isUnit.map _
  · rw [RingHom.comp_apply, e, map_mul, map_natCast]
    dsimp only [i]
    rw [coe_eval₂RingHom, eval₂_X, ← mul_assoc,
      show (p : ℚ[X]) * _ = 1 from hp.unit.mul_inv, one_mul]
    exact (map_X _).symm
  · intro j hj
    have h := DFunLike.congr_fun hj X
    rw [RingHom.comp_apply, e, map_mul, map_natCast] at h
    exact ring_poly_ext (hp.mul_right_inj.mp h)

open AlgebraicGeometry in
lemma exists_chartModel (S : Stage) (p : ℕ) [Fact p.Prime] (c : S.Chart) :
    Nonempty (ChartModel S p c) := by
  obtain ⟨_, _⟩ := (loc_scale p).flat_mono
  have : Finite S.J := Finite.of_injective Opposite.unop Opposite.unop_injective
  obtain ⟨G, a, h, _⟩ := SFT.exists_projective_model
    (S.C.chart c) (S.C.projective_chart c) (Sp.map (scale p))
  exact ⟨⟨G, h, a⟩⟩

/-! ### The model evaluation -/

open MeasureET
attribute [local instance] SchemeU.action

variable {I : Type} [Fintype I] [DecidableEq I] {K : TraceKit S.base.line S.a}
    (p : ℕ) [Fact p.Prime] (T : BaseTransport S I K) (l : ℕ) {m : ℕ}

abbrev ordScalar (S : Stage) (p : ℕ) [Fact p.Prime] (d : Side) :=
  (chartOrd S d).map.comp (scale p)

/-- Evaluate s=pZ, using the luminous lifted coordinate. -/
def Aura.integral (d : Side) : ℤ[X] →+* Aura T (cap (p := p) d) l :=
  (aeval (p*coord p T l d)).toRingHom

lemma restrict_integral (hf : S.Fortified (prime p)) (d : Side) :
    (Aura.restrict d).toRingHom.comp (Aura.integral p T l d) =
      (Aura.ordinaryEval T l hf).comp (ordScalar S p d) := by
  refine ring_poly_ext ?_
  simp only [RingHom.comp_apply, Aura.integral, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, map_mul, map_natCast]
  rw [scale, Beacon.scale_X]
  simp [Aura.ordinaryEval_coord, Aura.z]

variable {p} {D : ChartModel S p (chart S d)}

def ChartModel.report (D : ChartModel S p (chart S d))
    (b : Bound S (chart S d) m) : D.H m → S.Total :=
  fun x => S.rat (chartOrd S d) (D.toBundle b x)

lemma report_bc [SchemeU.Facts] [Tray.Poincare.{0}]
    (D : ChartModel S p (chart S d)) (b : Bound S (chart S d) m) :
    IsBC (ordScalar S p d) (D.report b) := by
  obtain ⟨_, h⟩ := (loc_scale p).comp (loc_ord S d)
  exact D.isBC_total b _ _ h

/-- Input to extension by scalars: a semilinear model evaluation on one side.
We include the localization assertion in the structure (supplied by `report_bc`). -/
structure Scan (D : ChartModel S p (chart S d)) (m : ℕ) where
  hf : S.Fortified (prime p)
  bound : Bound S (chart S d) m
  bc : IsBC (ordScalar S p d) (D.report bound)
  eval : D.H m →ₛₗ[Aura.integral p T l d] (I → Aura T (cap (p := p) d) l)

variable {T l}

namespace Scan

variable (r : Scan T l D m)

abbrev scalar := Aura.ordinaryEval T l r.hf

private def narrow :
    D.H m →ₛₗ[r.scalar.comp (ordScalar S p d)] (I → Belt p T l) where
  toFun x i := Aura.restrict d (r.eval x i)
  map_add' x y := by funext i; rw [map_add, Pi.add_apply, map_add]; rfl
  map_smul' a x := by
    funext i
    rw [LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrArg (· * _) (DFunLike.congr_fun (restrict_integral p T l r.hf d) a)

/-- Luminous evaluation of the ordinary module, via localization. -/
@[no_expose] def total : S.Total →ₛₗ[r.scalar] (I → Belt p T l) :=
  r.bc.liftₛₗ _ r.narrow

lemma total_report (y : D.H m) :
    r.total (D.report r.bound y) = fun i => Aura.restrict d (r.eval y i) :=
  r.bc.liftₛₗ_apply _ r.narrow y

open Matrix

variable (e : S.C.AffBasis S.r I)

/-- Pre-vertical period matrix living over the belt Aura. -/
def mat : Matrix I I (Belt p T l) :=
  .of fun i j => r.total (S.rat S.first (e j)) i

def period (g : K.Arrow (.gauss _ p)) (xs : XRoot p) : Matrix I I (BTGauss p l) :=
  (r.mat e).map (Aura.test g xs)

lemma period_apply (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (i j) :
    r.period e g xs i j = Aura.test g xs (r.total (S.rat S.first (e j)) i) := rfl

open Filter

lemma period_bound : ∃ c : ℝ, ∀ g xs i j, ‖r.period e g xs i j‖ ≤ c := by
  have h : ∀ᶠ c : ℝ in atTop, ∀ i j g xs, ‖r.period e g xs i j‖ ≤ c := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    obtain ⟨c, hc⟩ := Aura.bound_test (r.mat e i j)
    exact (eventually_ge_atTop c).mono fun _ hb _ _ => (hc ..).trans hb
  exact h.exists.imp (fun _ hc g xs i j => hc i j g xs)

lemma period_lip : ∃ c : ℝ, ∀ g (xs ys : XRoot p) n, xs.z n = ys.z n →
    ∀ i j, ‖r.period e g xs i j - r.period e g ys i j‖ ≤ c / p ^ n := by
  have h : ∀ᶠ c : ℝ in atTop, ∀ i j g (xs ys : XRoot p) n, xs.z n = ys.z n →
      ‖r.period e g xs i j - r.period e g ys i j‖ ≤ c / p ^ n := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    obtain ⟨c, hc⟩ := Aura.lip (r.mat e i j)
    exact (eventually_ge_atTop c).mono fun _ hb _ _ _ _ h =>
      (hc _ _ _ _ h).trans (div_le_div_of_nonneg_right hb (by positivity))
  exact h.exists.imp (fun _ hc g xs ys n h i j => hc i j g xs ys n h)

lemma period_gal (σ : PX.C p →ₐ[PX.K p] PX.C p) (hσ : Isometry σ)
    (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    r.period e (K.changePt (TracePt.gaussEnd _ σ) g)
      (xs.map σ.toRingHom (σ.commutes (Xk p))) =
      (r.period e g xs).map (BT.map p l (Arith.Local.mapInt σ.toRingHom hσ)) :=
  Matrix.ext (fun i j => (Aura.gal σ hσ g xs (r.mat e i j)).symm)

lemma test_total [NeZero l] (g : K.Arrow (.gauss _ p)) (xs : XRoot p)
    (y : S.Bundle S.C.aff) (i : I) :
    Aura.test g xs (r.total (S.rat S.first y) i) =
      (r.period e g xs *ᵥ (fun j => xs.eval l (aeval (Xk p) (e.repr y j)))) i := by
  conv_lhs =>
    rw [← e.sum_repr y, map_sum, map_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, Pi.smul_apply,
    smul_eq_mul, map_mul, mul_comm, period_apply]
  have sc : ∀ q, r.scalar (S.first.map q) = aeval (Aura.z p T l .left) q :=
    Aura.ordinaryEval_poly T l r.hf .left
  rw [sc, mapEval, Aura.test_left, mapEval, xs.eval_Xk]

/-! ### Pre-composition action -/

abbrev preMat (T : BaseTransport S I K) (p : ℕ) [Fact p.Prime] (l : ℕ) (k : K.Γ) :
    Matrix I I (BTGauss p l) :=
  (T.rhoC k).val.map ((algebraMap ℤ_[p] _).comp (zPr p))

variable (g : K.Arrow (.gauss _ p)) (xs : XRoot p)

def evalGauss (y : D.H m) : I → BTGauss p l :=
  fun i => Aura.ev (belt_sub d (gauss_belt g xs)) (r.eval y i)

def totalGauss (x : S.Total) : I → BTGauss p l :=
  fun i => Aura.test g xs (r.total x i)

lemma totalGauss_report (y : D.H m) :
    r.totalGauss g xs (D.report r.bound y) = r.evalGauss g xs y := by
  funext i
  unfold totalGauss
  rw [total_report]
  exact Aura.ev_res ..

lemma totalGauss_zero : r.totalGauss g xs 0 = 0 := by
  funext i
  simp [totalGauss]

lemma totalGauss_add (x y : S.Total) :
    r.totalGauss g xs (x+y) = r.totalGauss g xs x + r.totalGauss g xs y := by
  funext i
  simp [totalGauss]

lemma totalGauss_smul (a : S.R) (x : S.Total) :
    r.totalGauss g xs (a • x) = Aura.test g xs (r.scalar a) • r.totalGauss g xs x := by
  funext i
  simp only [totalGauss, LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul]

lemma test_scalar_path (h : K.Arrow (.gauss _ p)) (a : S.R) :
    Aura.test g xs (r.scalar a) = Aura.test h xs (r.scalar a) := by
  refine DFunLike.congr_fun
    (ord_ext (i := (Aura.test g xs).toRingHom.comp r.scalar)
      (j := (Aura.test h xs).toRingHom.comp r.scalar) ?_) a
  simp [scalar, Aura.ordinaryEval_t, Aura.test_left]

def Pre : Prop :=
  ∀ (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (k : K.Γ) (y : D.H m),
    r.evalGauss g xs y = preMat T p l k *ᵥ r.evalGauss (K.pre g k) xs y

lemma total_pre (h : r.Pre) (k : K.Γ) (x : S.Total) :
    r.totalGauss g xs x = preMat T p l k *ᵥ r.totalGauss (K.pre g k) xs x := by
  induction x using r.bc.induction with
  | add _ _ hx hy => rw [totalGauss_add, totalGauss_add, hx, hy, mulVec_add]
  | smul a y =>
    rw [totalGauss_smul, totalGauss_smul, mulVec_smul, totalGauss_report, totalGauss_report,
      test_scalar_path r g xs (K.pre g k), h g xs k y]

lemma period_pre (h : r.Pre) (k : K.Γ) :
    r.period e g xs = preMat T p l k * r.period e (K.pre g k) xs :=
  Matrix.ext fun i j => congrFun (r.total_pre g xs h k (S.rat S.first (e j))) i

/-! ### Pole bounds -/

private lemma clears (x : S.Total) (i : I) :
    ∀ᶠ b : ℕ in atTop, ∃ z : Aura T (cap (p := p) d) l,
      aeval (Aura.z p T l d) (denom S d) ^ b * r.total x i = Aura.restrict d z := by
  induction x using r.bc.induction with
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s+t, by rw [map_add, Pi.add_apply, mul_add, hs, ht, map_add]⟩
  | smul a y =>
    obtain ⟨n, q, hq⟩ := clears_ord S d a
    have h := congrArg r.scalar hq
    rw [map_mul, map_pow, scalar, Aura.ordinaryEval_poly, Aura.ordinaryEval_poly] at h
    filter_upwards [eventually_ge_atTop n] with b hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨aeval (Aura.coord p T l d) (denom S d) ^ k *
      (aeval (Aura.coord p T l d) q * r.eval y i), ?_⟩
    rw [add_comm, pow_add, LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, total_report,
      mul_assoc, ← mul_assoc (_ ^ n), scalar, h]
    rw [map_mul, map_pow, map_mul, mapEval, mapEval]
    rfl

variable [NeZero l]

private def factor (S : Stage) (l : ℕ) [NeZero l] (xs : RootsOf p Xd) :
    Side → Probe p → BTGauss p l
  | .left => (disc l xs).eval S.C.d
  | .right => (disc l xs).rev S.C.d

private lemma probe_factor (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) :
    Aura.probes h xs (aeval (Aura.z p T l d) (denom S d)) = factor S l xs d := by
  rw [mapEval]
  cases d
  · have e : Aura.probes h xs (Aura.z p T l .left) = (disc l xs).x :=
      funext fun σ => Aura.test_left ..
    rw [e]
    rfl
  · have e : Aura.probes h xs (Aura.z p T l .right) = (disc l xs).y :=
      funext fun σ => Aura.test_right ..
    rw [e, denom, map_mul, aeval_X, factor, Disc.rev_eq]

private lemma pole_side :
    ∀ᶠ b : ℕ in atTop, ∀ i j (h : K.Arrow (.generic _)) (xs : RootsOf p Xd),
      factor S l xs d ^ b *
        (fun σ => r.period e (K.changePt (TracePt.probe _ σ) h) (σ.roots xs) i j)
        ∈ d.functions p l := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  filter_upwards [clears r (S.rat S.first (e j)) i] with b ⟨z, hz⟩ h xs
  have t := congrArg (Aura.probes h xs) hz
  rw [map_mul, map_pow, probe_factor] at t
  exact t.symm ▸ Aura.probes_mem z h xs

variable {D₁ : ChartModel S p (chart S .left)} {D₂ : ChartModel S p (chart S .right)}

lemma pole {m' : ℕ} (a : Scan T l D₁ m) (b : Scan T l D₂ m')
    (he : a.period e = b.period e) :
    ∃ n : ℕ, ∀ (h : K.Arrow (.generic _)) (xs : RootsOf p Xd) i j,
      (disc l xs).Pole S.C.d n
        (fun σ => a.period e (K.changePt (TracePt.probe _ σ) h) (σ.roots xs) i j) := by
  obtain ⟨n, ha, hb⟩ := ((pole_side a e).and (pole_side b e)).exists
  refine ⟨n, fun h xs i j => (Disc.pole_iff _).mpr ⟨ha i j h xs, ?_⟩⟩
  rw [he]
  exact hb i j h xs

end Scan
end OAI.NumberTheory.Transcendence.Deep.Rel
