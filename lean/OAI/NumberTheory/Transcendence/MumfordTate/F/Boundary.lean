module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.LogOp

import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Pole budgets over a split boundary

Using the ordinary Laurent expansions at the cusp, at infinity, and at
other punctures. No field or domain hypothesis: the application (§F)
is to reductions modulo pⁿ.

Main lemma `Boundary.degree_cleared`: bounds on pole orders away from
the cusp give degree bounds for the cusp expansion after clearing a
power of Q. No pole bound at the cusp itself is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Base

open Polynomial HahnSeries LaurentSeries
open scoped PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The parameter, as a Laurent series. -/
def param (R : Type*) [CommRing R] : R⸨X⸩ := single 1 1

lemma map_param (f : R →+* S) : mapHom f (param R) = param S := by
  rw [param, mapHom_single, map_one, param]

lemma coe_X : ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) = param R :=
  ofPowerSeries_X ..

lemma isUnit_param : IsUnit (param R) :=
  isUnit_single_one _

lemma param_pow (n : ℕ) : param R ^ n = single (n : ℤ) 1 := by
  simp [param, single_pow]

lemma hasOrder_param : HasOrder (param R) 1 :=
  hasOrder_single ..

lemma eval_param (P : R[X]) :
    P.eval₂ (algebraMap R R⸨X⸩) (param R) = algebraMap R[X] _ P := by
  rw [show param R = algebraMap R[X] _ X from ?_]
  · exact eval₂_algebraMap_X P (IsScalarTower.toAlgHom ..)
  · rw [IsScalarTower.algebraMap_apply _ R⟦X⟧]
    exact (coe_X (R := R)).symm.trans (congrArg (ofPowerSeries ℤ R) Polynomial.coe_X.symm)

lemma eval_param_coeff (P : R[X]) (i : ℕ) :
    (algebraMap R[X] R⸨X⸩ P).coeff i = P.coeff i :=
  (coeff_coe_powerSeries (P : R⟦X⟧) i).trans (Polynomial.coeff_coe ..)

lemma coeff_eval_infinity (P : R[X]) (i : ℤ) :
    (P.eval₂ (algebraMap R R⸨X⸩) (F.infinity R)).coeff (-i) =
      (algebraMap R[X] R⸨X⸩ P).coeff i := by
  rw [← eval_param]
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [eval₂_add, eval₂_add, HahnSeries.coeff_add, HahnSeries.coeff_add, ihP, ihQ]
  | monomial n r =>
    rw [eval₂_monomial, eval₂_monomial, param_pow, F.infinity, single_pow]
    change (single (0 : ℤ) r * single _ _).coeff (-i) = (single (0 : ℤ) r * single _ _).coeff i
    simp [coeff_single]

variable (B : Base)

def series (z : R⸨X⸩) (hz : B.Ordinary z) :
    B.Coord R →+* R⸨X⸩ :=
  B.eval (algebraMap R _) z hz

lemma series_t (z : R⸨X⸩) (hz) : B.series z hz (B.t R) = z :=
  B.eval_t _ _ _

lemma series_qval (z : R⸨X⸩) (hz) :
    B.series z hz (B.qval (B.t R)) = B.qval z := by
  rw [map_qval, series_t]

lemma series_dval (z : R⸨X⸩) (hz) :
    B.series z hz (B.dval (B.t R)) = B.dval z := by
  rw [map_dval, series_t]

lemma series_poly (z : R⸨X⸩) (hz) (P : R[X]) :
    B.series z hz (algebraMap R[X] _ P) = P.eval₂ (algebraMap R _) z :=
  B.eval_poly ..

lemma series_map (f : R →+* S) {z : R⸨X⸩} (hz) (z' : S⸨X⸩) (hz')
    (h : mapHom f z = z') (x : B.Coord R) :
    mapHom f (B.series z hz x) = B.series z' hz' (B.map f x) := by
  refine DFunLike.congr_fun (f := (mapHom f).comp (B.series z hz))
    (g := (B.series z' hz').comp (B.map f)) ?_ x
  apply B.coord_ext
  · intro r; simp [series, mapHom_algebraMap]
  · simp [series_t, h]

section Cusp

def atCusp (R : Type*) [CommRing R] : B.Coord R →+* R⸨X⸩ :=
  B.series (param R) B.ordinary_X

@[simp] lemma atCusp_t : B.atCusp R (B.t R) = param R :=
  B.series_t ..

lemma atCusp_poly (P : R[X]) :
    B.atCusp R (algebraMap R[X] _ P) = algebraMap R[X] _ P := by
  erw [atCusp, series_poly, eval_param]

@[simp] lemma atCusp_algebraMap (x : R) :
    B.atCusp R (algebraMap R _ x) = algebraMap R _ x :=
  B.eval_algebraMap _ _ B.ordinary_X _

lemma atCusp_map (f : R →+* S) (x : B.Coord R) :
    mapHom f (B.atCusp R x) = B.atCusp S (B.map f x) :=
  B.series_map f _ _ _ (map_param f) x

lemma dval_t :
    B.dval (B.t R) = algebraMap R[X] _ (B.dOver R) := by
  rw [← eval₂_t, ← eval_map, map_dOver, dval]

lemma qval_t :
    B.qval (B.t R) = algebraMap R[X] _ (B.QOver R) := by
  rw [← eval₂_t, ← eval_map, map_QOver, qval]

lemma frac (x : B.Coord R) :
    ∃ n : ℕ, ∃ P : R[X],
      x * B.dval (B.t R) ^ n = algebraMap R[X] _ P := by
  obtain ⟨⟨P, d, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (B.dOver R)) x
  exact ⟨n, P, by rw [dval_t, ← map_pow]; exact h⟩

lemma unit_dval_t : IsUnit (B.dval (B.t R)) :=
  B.ordinary_t R

lemma unit_qval_param : IsUnit (B.qval (param R)) :=
  B.ordinary_X.qval

lemma qval_param :
    B.qval (param R) = algebraMap R[X] _ (B.QOver R) := by
  rw [← B.atCusp_t, ← map_qval, qval_t, atCusp_poly]

lemma atCusp_injective : Function.Injective (B.atCusp R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, P, h⟩ := B.frac x
  have hP : algebraMap R[X] R⸨X⸩ P = 0 := by
    rw [← atCusp_poly B, ← h, map_mul, hx, zero_mul]
  have : P = 0 := by
    ext i
    rw [← eval_param_coeff, hP, HahnSeries.coeff_zero, Polynomial.coeff_zero]
  apply (B.unit_dval_t.pow n).mul_left_inj.mp
  rw [h, this, map_zero, zero_mul]

end Cusp

section Local

/-- The translated coordinate in a finite chart, as power series. -/
def nearPS (a : R) : R⟦X⟧ :=
  PowerSeries.C a + PowerSeries.X

def near (a : R) : R⸨X⸩ :=
  nearPS a

@[simp] lemma constantCoeff_nearPS (a : R) :
    PowerSeries.constantCoeff (nearPS a) = a := by
  simp [nearPS]

lemma near_eq (a : R) : near a = algebraMap R _ a + param R := by
  rw [near, nearPS, map_add, ofPowerSeries_C, coe_X]; rfl

lemma map_near (f : R →+* S) (a : R) : mapHom f (near a) = near (f a) := by
  rw [near_eq, near_eq, map_add, mapHom_algebraMap, map_param]

@[simp] lemma near_zero : near (0 : R) = param R := by
  rw [near_eq, map_zero, zero_add]

lemma hasOrder_near (a : R) : HasOrder (near a) 0 :=
  hasOrder_coe _

lemma eval_at_root_of_bound (a : R) (P : R[X])
    (h : HasOrder (P.eval₂ (algebraMap R _) (near a)) 1) :
    P.eval a = 0 := by
  let s := P.eval₂ PowerSeries.C (nearPS a)
  have he : (s : R⸨X⸩) = P.eval₂ (algebraMap R _) (near a) := by
    unfold s
    have hmap : (ofPowerSeries ℤ R).comp PowerSeries.C = algebraMap R R⸨X⸩ :=
      RingHom.ext (fun x => ofPowerSeries_C ..)
    rw [hom_eval₂, hmap, near]
  have hc : PowerSeries.constantCoeff s = P.eval a := by
    unfold s
    have hmap : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id R :=
      RingHom.ext PowerSeries.constantCoeff_C
    rw [hom_eval₂, hmap, constantCoeff_nearPS]; rfl
  rw [← hc, ← PowerSeries.coeff_zero_eq_constantCoeff,
      ← coeff_coe_powerSeries, he]
  exact h.coeff_eq_zero (by omega)

lemma hasOrder_dval_near (a : R) (ha : B.dval a = 0) :
    HasOrder (B.dval (near a)) 1 := by
  have : PowerSeries.X ∣ B.dval (nearPS a) := by
    rw [PowerSeries.X_dvd_iff, map_dval, constantCoeff_nearPS, ha]
  obtain ⟨s, hs⟩ := this
  rw [near, ← map_dval, hs, map_mul, coe_X]
  exact hasOrder_param.mul (hasOrder_coe s)

end Local

section Boundary

abbrev Roots := Fin B.Q.natDegree

def lc (R : Type*) [CommRing R] : R :=
  (B.QOver R).coeff B.Q.natDegree

lemma map_lc (f : R →+* S) : f (B.lc R) = B.lc S := by
  rw [lc, lc, ← coeff_map, map_QOver]

/-- A split, separated boundary, enumerating just the non-cusp finite punctures. -/
structure Boundary (R : Type*) [CommRing R] where
  root : B.Roots → R
  factor : B.QOver R = Polynomial.C (B.lc R) * ∏ i, (X - Polynomial.C (root i))
  lc : IsUnit (B.lc R)
  unit (i) : IsUnit (root i)
  sub {i j} : i ≠ j → IsUnit (root i - root j)

namespace Boundary

variable {B} (D : B.Boundary R)

/-- Move the splitting along a coefficient homomorphism. -/
def map (f : R →+* S) : B.Boundary S where
  root := f ∘ D.root
  factor := by
    rw [← B.map_QOver f, D.factor]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Function.comp_apply, B.map_lc f]
  lc := by rw [← B.map_lc f]; exact D.lc.map _
  unit i := (D.unit i).map f
  sub h := by rw [Function.comp_apply, Function.comp_apply, ← map_sub]; exact (D.sub h).map _

@[simp] lemma root_map (f : R →+* S) (i) : (D.map f).root i = f (D.root i) := rfl

def avoid (i : B.Roots) (x : R) : R :=
  B.lc R * ∏ j ∈ Finset.univ.erase i, (x - D.root j)

lemma map_avoid (f : R →+* S) (i) (x : R) :
    f (D.avoid i x) = (D.map f).avoid i (f x) := by
  simp only [avoid, map_mul, map_prod, map_sub, root_map, B.map_lc f]

lemma qval (x : R) :
    B.qval x = B.lc R * ∏ i, (x - D.root i) := by
  rw [Base.qval, D.factor, eval_mul, eval_prod]
  simp only [eval_C, eval_sub, eval_X]

lemma qval_eq (i : B.Roots) (x : R) :
    B.qval x = (x - D.root i) * D.avoid i x := by
  rw [D.qval, avoid, mul_left_comm (_ - _), Finset.mul_prod_erase _ (fun j => x - D.root j)
    (Finset.mem_univ i)]

@[simp] lemma qval_root (i) : B.qval (D.root i) = 0 := by
  rw [D.qval_eq i, sub_self, zero_mul]

lemma dval_root (i) : B.dval (D.root i) = 0 := by
  rw [B.dval_eq, D.qval_root, mul_zero]

lemma unit_avoid (i) : IsUnit (D.avoid i (D.root i)) := by
  refine D.lc.mul (IsUnit.prod_iff.mpr fun j hj => ?_)
  exact D.sub (Ne.symm (Finset.mem_erase.mp hj).1)

lemma nearPS_unit (i) : IsUnit (nearPS (D.root i)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_nearPS]
  exact D.unit i

lemma nearPS_factor (i) :
    ∃ v : R⟦X⟧, IsUnit v ∧ B.qval (nearPS (D.root i)) = PowerSeries.X * v := by
  let x := nearPS (D.root i)
  let E := D.map PowerSeries.C
  refine ⟨E.avoid i x, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_avoid]
    convert (E.map PowerSeries.constantCoeff).unit_avoid i using 2
    simp [x, E]
  · rw [E.qval_eq i x]
    have hj : x - E.root i = PowerSeries.X := by simp [x, E, nearPS]
    rw [hj]

lemma near_factor (i) :
    ∃ v : R⟦X⟧, IsUnit v ∧ B.qval (near (D.root i)) = param R * v := by
  obtain ⟨v, u, h⟩ := D.nearPS_factor i
  exact ⟨v, u, by rw [near, ← map_qval, h, map_mul, coe_X]⟩

lemma ordinary_near (i) : B.Ordinary (near (D.root i)) := by
  obtain ⟨v, u, h⟩ := D.near_factor i
  rw [ordinary_iff_dval, dval_eq, h]
  exact ((D.nearPS_unit i).map (ofPowerSeries ℤ R)).mul (isUnit_param.mul (u.map _))

lemma hasOrder_qval_near (i) : HasOrder (B.qval (near (D.root i))) 1 := by
  obtain ⟨v, -, h⟩ := D.near_factor i
  rw [h]
  exact hasOrder_param.mul (hasOrder_coe v)

end Boundary

lemma coeff_qval_infinity (i : ℤ) :
    (B.qval (F.infinity R)).coeff (-i) =
      (algebraMap R[X] R⸨X⸩ (B.QOver R)).coeff i := by
  rw [← coeff_eval_infinity, ← eval_map, map_QOver, qval]

lemma hasOrder_qval_infinity : HasOrder (B.qval (F.infinity R)) (-B.Q.natDegree) := by
  rw [hasOrder_iff]
  intro i hi
  rw [← neg_neg i, coeff_qval_infinity]
  exact DegreeLE.poly (B.QOver R) _ (by have := B.natDegree_QOver_le R; omega)

namespace Boundary

variable {B} (D : B.Boundary R)

include D in
lemma ordinary_infinity : B.Ordinary (F.infinity R) := by
  rw [ordinary_iff_dval, dval_eq]
  apply (F.isUnit_infinity R).mul
  apply B.hasOrder_qval_infinity.isUnit
  rw [coeff_qval_infinity, eval_param_coeff]
  exact D.lc

/-- Expansion at a non-cusp finite puncture. -/
def atRoot (i : B.Roots) : B.Coord R →+* R⸨X⸩ :=
  B.series _ (D.ordinary_near i)

/-- Expansion at infinity. -/
def atInfinity : B.Coord R →+* R⸨X⸩ :=
  B.series _ D.ordinary_infinity

lemma atRoot_t (i) : D.atRoot i (B.t R) = near (D.root i) :=
  B.series_t _ (D.ordinary_near i)

lemma atInfinity_t : D.atInfinity (B.t R) = F.infinity R :=
  B.series_t _ D.ordinary_infinity

lemma atRoot_map (f : R →+* S) (i) (x : B.Coord R) :
    mapHom f (D.atRoot i x) = (D.map f).atRoot i (B.map f x) :=
  B.series_map f (D.ordinary_near i) _ ((D.map f).ordinary_near i) (map_near f _) _

lemma atInfinity_map (f : R →+* S) (x : B.Coord R) :
    mapHom f (D.atInfinity x) = (D.map f).atInfinity (B.map f x) :=
  B.series_map f D.ordinary_infinity _ (D.map f).ordinary_infinity
    (by simp [F.infinity]) _

end Boundary

end Boundary

section Separate

variable {ι : Type*} (r : ι → R) (hr : Pairwise fun i j => IsUnit (r i - r j))
include hr

lemma linear_prod_dvd (P : R[X]) (h : ∀ i, P.eval (r i) = 0) (s : Finset ι) :
    (∏ i ∈ s, (X - Polynomial.C (r i))) ∣ P :=
  Finset.prod_dvd_of_coprime
    (fun _ _ _ _ e => isCoprime_X_sub_C_of_isUnit_sub (hr e))
    (fun i _ => dvd_iff_isRoot.mpr (h i))

variable [Infinite ι]

lemma eq_zero_separated (P : R[X]) (h : ∀ i, P.eval (r i) = 0) : P = 0 := by
  nontriviality R
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (P.natDegree+1)
  obtain ⟨g, hg⟩ := linear_prod_dvd r hr P h s
  by_cases hg0 : g = 0
  · rw [hg, hg0, mul_zero]
  have e := congrArg Polynomial.natDegree hg
  rw [(monic_prod_X_sub_C ..).natDegree_mul' hg0, natDegree_prod_of_monic _ _
    (fun i _ => monic_X_sub_C _)] at e
  simp [hs] at e; omega

lemma detect_points (ho : ∀ i, B.Ordinary (r i)) (x : B.Coord R)
    (hx : ∀ i, B.eval (RingHom.id R) (r i) (ho i) x = 0) :
    x = 0 := by
  obtain ⟨n, P, h⟩ := B.frac x
  have hP : P = 0 := by
    apply eq_zero_separated r hr
    intro i
    rw [Polynomial.eval, ← B.eval_poly _ _ (ho i), ← h, map_mul, hx, zero_mul]
  apply (B.unit_dval_t.pow n).mul_left_inj.mp
  rw [h, hP, map_zero, zero_mul]

end Separate

namespace Boundary

variable {B} (D : B.Boundary R)

lemma Q_dvd (P : R[X]) (h : ∀ i, P.eval (D.root i) = 0) :
    B.QOver R ∣ P := by
  rw [D.factor]
  refine dvd_trans ?_ (linear_prod_dvd D.root (fun _ _ => D.sub) P h Finset.univ)
  simpa using mul_dvd_mul ((D.lc.map Polynomial.C).dvd (a := 1))
    (dvd_refl (∏ i, (X - Polynomial.C (D.root i))))

lemma d_dvd (P : R[X]) (h0 : P.eval 0 = 0) (h : ∀ i, P.eval (D.root i) = 0) :
    B.dOver R ∣ P := by
  obtain ⟨g, rfl⟩ := D.Q_dvd P h
  rw [eval_mul, ← coeff_zero_eq_eval_zero, B.coeff_zero_QOver, one_mul] at h0
  have : X ∣ g := by simpa using dvd_iff_isRoot.mpr (show g.IsRoot 0 from h0)
  rw [dOver, mul_comm]
  exact mul_dvd_mul_left _ this

/-- If the finite expansions have no poles, the function is polynomial. -/
lemma polynomial (x : B.Coord R)
    (h0 : HasOrder (B.atCusp R x) 0)
    (h : ∀ i, HasOrder (D.atRoot i x) 0) :
    ∃ P : R[X], x = algebraMap R[X] _ P := by
  obtain ⟨n, P, hx⟩ := B.frac x
  induction n generalizing P with
  | zero => rw [pow_zero, mul_one] at hx; exact ⟨P, hx⟩
  | succ n ih =>
    have vanish (a : R) (ha : B.dval a = 0) (ho : B.Ordinary (near a))
        (hx' : HasOrder (B.series _ ho x) 0) :
        P.eval a = 0 := by
      apply eval_at_root_of_bound
      rw [← B.series_poly _ ho, ← hx, map_mul, map_pow, B.series_dval]
      exact (hx'.mul ((B.hasOrder_dval_near _ ha).pow _)).mono (by omega)
    have hP : B.dOver R ∣ P := by
      apply D.d_dvd
      · apply vanish _ (by rw [B.dval_eq, zero_mul]) (by rw [near_zero]; exact B.ordinary_X)
        simpa only [atCusp, near_zero] using h0
      · intro i
        exact vanish _ (D.dval_root _) (D.ordinary_near _) (h i)
    obtain ⟨g, hg⟩ := hP
    apply ih g
    apply B.unit_dval_t.mul_left_inj.mp
    rw [mul_assoc, ← pow_succ, hx, hg, map_mul, ← B.dval_t, mul_comm]

lemma coeff_pair_poly (P : R[X]) (i : ℤ) :
    (D.atInfinity (algebraMap R[X] _ P)).coeff (-i) =
      (B.atCusp R (algebraMap R[X] _ P)).coeff i := by
  rw [atInfinity, series_poly, coeff_eval_infinity, atCusp_poly]

lemma coeff_pair (x : B.Coord R)
    (h : ∀ i, HasOrder (D.atRoot i x) 0) (j : ℤ) :
    (D.atInfinity x).coeff (-j) = (B.atCusp R x).coeff j := by
  let k : ℕ := (-(B.atCusp R x).order).toNat
  let y := B.t R ^ k * x
  have h0 : HasOrder (B.atCusp R y) 0 := by
    unfold y
    rw [map_mul, map_pow, atCusp_t, param_pow, hasOrder_single_one_mul_iff]
    exact (hasOrder_order _).mono (by omega)
  have hr (i) : HasOrder (D.atRoot i y) 0 := by
    unfold y
    rw [map_mul, map_pow, atRoot_t]
    simpa using ((hasOrder_near (D.root i)).pow k).mul (h i)
  obtain ⟨P, hP⟩ := D.polynomial y h0 hr
  have e := D.coeff_pair_poly P (j + k)
  unfold y at hP
  rw [← hP, map_mul, map_mul, map_pow, map_pow, atInfinity_t, atCusp_t,
      param_pow, F.infinity, single_pow, coeff_single_mul, coeff_single_mul] at e
  simpa using e

/-- A common pole budget away from zero. -/
structure Budget (x : B.Coord R) (n : ℕ) : Prop where
  valid (i) : HasOrder (D.atRoot i x) (-n)
  infinity : HasOrder (D.atInfinity x) (-n)

lemma degree_cleared (x : B.Coord R) (n : ℕ)
    (h : D.Budget x n) :
    DegreeLE (B.qval (param R) ^ n * B.atCusp R x) (((B.Q.natDegree : ℤ) + 1) * n) := by
  let y := B.qval (B.t R) ^ n * x
  have hr (i) : HasOrder (D.atRoot i y) 0 := by
    unfold y
    rw [map_mul, map_pow, map_qval, atRoot_t]
    simpa using ((D.hasOrder_qval_near i).pow n).mul (h.valid i)
  have hi : HasOrder (D.atInfinity y) (-(((B.Q.natDegree : ℤ) + 1) * n)) := by
    unfold y
    rw [map_mul, map_pow, map_qval, atInfinity_t,
        mul_comm (_ + 1), mul_add, mul_one, neg_add, ← mul_neg]
    exact (B.hasOrder_qval_infinity.pow n).mul h.infinity
  intro i hle
  rw [← B.atCusp_t, ← map_qval, ← map_pow, ← map_mul, ← D.coeff_pair y hr i]
  exact hi.coeff_eq_zero (neg_lt_neg hle)

end Boundary

section Existence

open Arith.Local F Filter

lemma boundary_algebraically_closed (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    Nonempty (B.Boundary K) := by
  let s : Finset K := ⟨_, nodup_roots (B.separable_QOver K)⟩
  have hp := IsAlgClosed.splits (B.QOver K)
  have card : Fintype.card s = B.Q.natDegree := by
    rw [Fintype.card_coe]
    exact hp.natDegree_eq_card_roots.symm.trans (B.natDegree_QOver K)
  have lc' : B.lc K = (B.QOver K).leadingCoeff := by
    rw [lc, Polynomial.leadingCoeff, natDegree_QOver]
  let e : B.Roots ≃ s := (Fintype.equivFinOfCardEq card).symm
  refine ⟨⟨fun i => e i, ?_, ?_, ?_, ?_⟩⟩
  · rw [e.prod_comp (fun x : s => X - Polynomial.C (x : K)),
      Finset.prod_coe_sort s (fun x => X - Polynomial.C x), lc']
    exact hp.eq_prod_roots
  · rw [lc', isUnit_iff_ne_zero, Polynomial.leadingCoeff_ne_zero]
    exact B.QOver_ne_zero K
  · intro i
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hr : B.qval (e i : K) = 0 :=
      (mem_roots (B.QOver_ne_zero K)).mp (e i).property
    rw [h, qval_zero] at hr
    exact one_ne_zero hr
  · intro i j h
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((Subtype.val_injective.comp e.injective).ne h))

lemma of_cofinite_primes {P : ∀ p : ℕ, [Fact p.Prime] → Prop}
    (h : ∀ᶠ p : Nat.Primes in cofinite, @P p ⟨p.prop⟩) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], P p := by
  rw [← Nat.cofinite_eq_atTop]
  apply ((mem_cofinite.mp h).image Subtype.val).subset
  intro p hp
  replace hp : ¬ (∀ [Fact p.Prime], P p) := hp
  push Not at hp
  obtain ⟨hp', h⟩ := hp
  exact ⟨⟨p, hp'.out⟩, h, rfl⟩

lemma eventually_boundary :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Nonempty (B.Boundary (Integers p)) := by
  apply of_cofinite_primes
  let K := AlgebraicClosure ℚ
  let : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
  obtain ⟨D⟩ := B.boundary_algebraically_closed K
  let σ (p : Nat.Primes) : K →+* ℂ_[p.val] :=
    (IsAlgClosed.lift (R := ℚ)).toRingHom
  have good (x : K) (hx : IsUnit x) : ∀ᶠ p in cofinite, ‖σ p x‖ = 1 := by
    filter_upwards [primes_eventually_norm_eq_one.{0}
      (Algebra.IsAlgebraic.isAlgebraic x) hx.ne_zero] with p hp
    exact hp _ (σ p)
  have roots : ∀ᶠ p in cofinite, ∀ i, ‖σ p (D.root i)‖ = 1 :=
    eventually_all.mpr (fun i => good _ (D.unit i))
  have subs : ∀ᶠ p in cofinite, ∀ i j, i ≠ j → ‖σ p (D.root i - D.root j)‖ = 1 := by
    simp only [eventually_all]
    exact fun _ _ h => good _ (D.sub h)
  filter_upwards [good _ D.lc, roots, subs] with p lc' roots' subs'
  let f := algebraMap (Integers p.val) ℂ_[p.val]
  let r (i : B.Roots) : Integers p.val := ⟨σ p (D.root i), (roots' i).le⟩
  refine ⟨⟨r, ?_, ?_, ?_, ?_⟩⟩
  · apply Polynomial.map_injective f Subtype.val_injective
    simp only [map_QOver, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, B.map_lc f]
    exact (D.map (σ p)).factor
  · apply isUnit_iff_norm.mpr
    change ‖f (B.lc _)‖ = 1
    rwa [B.map_lc, ← B.map_lc (σ p)]
  · exact fun i => isUnit_iff_norm.mpr (roots' i)
  · intro i j h
    apply isUnit_iff_norm.mpr
    change ‖σ p (D.root i) - σ p (D.root j)‖ = 1
    rw [← map_sub, subs' i j h]

end Existence

namespace Boundary

open IsLocalRing F

variable {B} (D : B.Boundary R) [IsLocalRing R]

lemma unit_avoid_near {i} {x : R} (h : ¬IsUnit (x - D.root i)) :
    IsUnit (D.avoid i x) := by
  refine D.lc.mul (IsUnit.prod_iff.mpr fun j hj => ?_)
  by_contra hj'
  have : D.root j - D.root i ∈ maximalIdeal R := by
    simpa using (maximalIdeal R).sub_mem (a := x - D.root i) (b := x - D.root j) h hj'
  exact this (D.sub (Finset.mem_erase.mp hj).1)

lemma exists_dvd_sub {r x : R} (hr : ¬ IsUnit r) (hx : r ∣ B.qval x) :
    ∃ i, r ∣ x - D.root i := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsUnit (x - D.root i) := by
    by_contra! h
    rw [D.qval] at hx
    exact hr (isUnit_of_dvd_unit hx (D.lc.mul (IsUnit.prod_univ_iff.mpr h)))
  rw [D.qval_eq i, (D.unit_avoid_near hi).dvd_mul_right] at hx
  exact ⟨i, hx⟩

lemma exists_next' {p : ℕ} [Fact p.Prime] (hp : ¬ IsUnit (p : R)) (i) :
    ∃ j, (p : R) ∣ D.root i ^ p - D.root j := by
  refine D.exists_dvd_sub hp ?_
  rw [← sub_zero (B.qval _), dvd_sub_iff_mod, map_qval, map_pow,
      ← frob_apply p (cast_quot_eq_zero p dvd_rfl), ← map_qval, ← map_qval,
      D.qval_root, map_zero, map_zero]

lemma exists_next {p : ℕ} [Fact p.Prime] (E : B.Boundary (Integers p)) (i) :
    ∃ j, (p : Integers p) ∣ E.root i ^ p - E.root j :=
  E.exists_next' (Arith.Local.p_mem_maximalIdeal p _) i

end Boundary

end OAI.NumberTheory.Transcendence.MumfordTate.L.Base
