module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Points
public import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ordered
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open Polynomial Function IsLocalRing

abbrev PairJ (p : ℕ) (B : Type) [CommRing B] : B →+* Loc p B := algebraMap _ _

structure ValPair (p : ℕ) (B : Type) [CommRing B] : Prop where
  nunit : ¬ IsUnit (p : B)
  inj : Injective (PairJ p B)
  test (x : Loc p B) : (∃ y, PairJ p B y = x) ∨ ∃ y, PairJ p B y * x = 1

variable {p : ℕ} {B : Type} [CommRing B]

namespace ValPair

variable (h : ValPair p B)
include h

lemma nontrivial_B : Nontrivial B := by
  cases subsingleton_or_nontrivial B
  · exact (h.nunit (Subsingleton.elim (p:B) 1 ▸ isUnit_one)).elim
  · assumption

lemma nontrivial_eta : Nontrivial (Loc p B) :=
  have := h.nontrivial_B
  h.inj.nontrivial

lemma mem_of_nunit {x : Loc p B} (hx : ¬ IsUnit x) : ∃ y, PairJ p B y = x := by
  rcases h.test x with hy|⟨y, e⟩
  · exact hy
  · exact (hx (isUnit_iff_exists_inv.mpr ⟨_, (mul_comm ..).trans e⟩)).elim

lemma local_eta : IsLocalRing (Loc p B) := by
  have := h.nontrivial_eta
  refine ⟨?_⟩
  intro x y e
  by_contra! n
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (unit_loc p B)
  obtain ⟨a, ha⟩ := h.mem_of_nunit (x := x*u) (fun t ↦ n.1 (isUnit_of_mul_isUnit_left t))
  obtain ⟨b, hb⟩ := h.mem_of_nunit (x := y*u) (fun t ↦ n.2 (isUnit_of_mul_isUnit_left t))
  exact h.nunit (isUnit_iff_exists_inv.mpr ⟨a+b, h.inj (by
    rw [map_mul, map_natCast, map_add, ha, hb, ← add_mul, e, one_mul, hu, map_one])⟩)

lemma dvd_or_dvd (x y : B) (hy : IsUnit (PairJ p B y)) : y ∣ x ∨ x ∣ y := by
  obtain ⟨z, hz⟩ := hy.dvd (a := PairJ p B x)
  rcases h.test z with ⟨a, rfl⟩|⟨a, e⟩
  · exact .inl ⟨a, h.inj (by rw [map_mul, hz])⟩
  · exact .inr ⟨a, h.inj (by rw [map_mul, hz, mul_assoc, mul_comm z, e, mul_one])⟩

lemma local_B : IsLocalRing B := by
  have := h.local_eta
  have := h.nontrivial_B
  refine ⟨?_⟩
  intro x y e
  have d : x ∣ y ∨ y ∣ x :=
    (isUnit_or_isUnit_of_add_one (show PairJ p B x + PairJ p B y = 1 by
      rw [← map_add, e, map_one])).elim
        (fun hx ↦ h.dvd_or_dvd _ _ hx)
        (fun hy ↦ (h.dvd_or_dvd _ _ hy).symm)
  rcases d with d | d
  · left; rw [isUnit_iff_dvd_one, ← e]; exact dvd_add dvd_rfl d
  · right; rw [isUnit_iff_dvd_one, ← e]; exact dvd_add d dvd_rfl

lemma power_dvd {x : B} (hx : ¬ IsUnit (PairJ p B x)) (n : ℕ) : (p:B)^n ∣ x :=
  (h.dvd_or_dvd x ((p:B)^n) (by rw [map_pow, map_natCast]; exact (unit_loc ..).pow _)).resolve_right
    (fun d ↦ hx (isUnit_of_dvd_unit (map_dvd _ d)
      (by rw [map_pow, map_natCast]; exact (unit_loc ..).pow _)))

section
variable [IsLocalRing (Loc p B)]
local notation "K" => ResidueField (Loc p B)
local notation "bar" => RingHom.comp (residue (Loc p B)) (PairJ p B)

/-- Integral elements of the residue field. -/
def v (h : ValPair p B) : ValuationSubring K where
  toSubring := (bar).range
  mem_or_inv_mem' := by
    intro x
    obtain ⟨x, rfl⟩ := residue_surjective x
    rcases h.test x with ⟨y, rfl⟩|⟨y, e⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨y, eq_inv_of_mul_eq_one_left
        (by rw [RingHom.comp_apply, ← map_mul, e, map_one])⟩

abbrev π : B →+* h.v := (bar).rangeRestrict

lemma aic_quot (hv : Deep.IsAIC h.v) (T : Type) [CommRing T]
    (g : B →+* T) (sg : Surjective g) (hn : IsNilpotent (p : T)) : Deep.IsAIC T := by
  have le : RingHom.ker h.π ≤ RingHom.ker g := by
    rintro x hx
    have ex : bar x = 0 := congrArg (fun y : h.v ↦ (y:K)) hx
    rw [RingHom.comp_apply, residue_eq_zero_iff] at ex
    obtain ⟨n, en⟩ := hn
    have d := map_dvd g (h.power_dvd ex n)
    rwa [map_pow, map_natCast, en, zero_dvd_iff] at d
  refine hv.of_surjective (h.π.liftOfSurjective (bar).rangeRestrict_surjective ⟨g, le⟩) ?_
  intro y
  obtain ⟨x, rfl⟩ := sg y
  exact ⟨h.π x, RingHom.congr_fun (RingHom.liftOfSurjective_comp h.π _ ⟨g, le⟩) x⟩

lemma aic_of_closed [IsAlgClosed K] : Deep.IsAIC h.v :=
  have : IsIntegrallyClosedIn h.v K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  .of_isIntegrallyClosedIn ((Deep.IsAIC.iff_isAlgClosed K).mpr inferInstance)

lemma closed_of_aic (hv : Deep.IsAIC h.v) : IsAlgClosed K :=
  (Deep.IsAIC.iff_isAlgClosed K).mp (hv.localization (nonZeroDivisors h.v) K)
end

end ValPair

def contracts (p : ℕ) (B : Type) [CommRing B] : Prop :=
  ∀ q : B[X], ∃ x, x = p * q.eval x

def hasRoots (p : ℕ) (B : Type) [CommRing B] : Prop :=
  ∀ q : B[X], q.Monic → q.natDegree ≠ 0 →
    (q.map (PairJ p B)).Separable → ∃ x, q.eval x = 0

lemma aic_of_sep_roots {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (L : Type) [Field L] [Algebra A L] [IsFractionRing A L] [CharZero L]
    (sep : ∀ q : A[X], q.Monic → q.natDegree ≠ 0 →
      (q.map (algebraMap A L)).Separable → ∃ x, q.eval x = 0) : Deep.IsAIC A := by
  let T := AlgebraicClosure L
  intro q hm hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q.map (algebraMap A T)) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, hm.natDegree_map]
    exact Nat.pos_of_ne_zero hd)
  rw [IsRoot, eval_map_algebraMap] at hx
  have hi : IsIntegral A x := ⟨q, hm, hx⟩
  obtain ⟨a, ha⟩ := sep _ (minpoly.monic hi) (minpoly.natDegree_pos hi).ne'
    (by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' L hi]
        exact (minpoly.irreducible (hi.tower_top)).separable)
  have : Module.IsTorsionFree A T := .trans L
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hi hx
  exact ⟨a, by rw [hg, eval_mul, ha, zero_mul]⟩

namespace ValPair

local notation "K" => ResidueField (Loc p B)

lemma aic_of_roots (h : ValPair p B) [IsLocalRing (Loc p B)] [CharZero K]
    (roots : hasRoots p B) : Deep.IsAIC h.v := by
  have := h.nontrivial_B
  apply aic_of_sep_roots K
  intro q hm hd sep
  obtain ⟨q, rfl, d, m⟩ := lifts_and_natDegree_eq_and_monic
    (show q ∈ lifts h.π from map_surjective h.π (RingHom.rangeRestrict_surjective _) q) hm
  have sep' : (q.map (PairJ p B)).Separable := by
    rw [← MixedTate.BG.Refine.sep_map m, ← isUnit_map_iff (residue _)]
    rwa [map_map, ← MixedTate.BG.Refine.sep_map m] at sep
  obtain ⟨x, hx⟩ := roots q m (d.trans_ne hd) sep'
  exact ⟨h.π x, by rw [eval_map_apply, hx, map_zero]⟩

end ValPair

namespace contracts

lemma affine (hc : contracts p B) (a : B) (q : B[X]) :
    ∃ x, x = a + p * q.eval x := by
  obtain ⟨y, hy⟩ := hc (q.comp (C a + X))
  rw [eval_comp, eval_add, eval_C, eval_X] at hy
  exact ⟨a+y, by rw [← hy]⟩

/-- Generic univariate Newton criterion over a ring. -/
lemma correct (q : B[X]) (x e : B) (he : q.eval x = e * ((derivative q).eval x)^2)
    (small : ∀ g : B[X], ∃ t, t = -1 + e * g.eval t) :
    ∃ y, q.eval y = 0 ∧ e ∣ y-x := by
  let d := (derivative q).eval x
  let r := (taylor x q).divX.divX
  have eq (z : B) : q.eval (z+x) = (r.eval z * z + d) * z + e*d^2 := by
    have s := divX_mul_X_add (taylor x q)
    conv_lhs at s => lhs; lhs; rw [← divX_mul_X_add (taylor x q).divX]
    rw [coeff_divX, taylor_coeff_zero, taylor_coeff_one, he] at s
    rw [← taylor_eval]
    conv_lhs => rw [← s]
    simp [d, r]
  obtain ⟨t, ht⟩ := small (-(r.comp (C (e*d) * X) * X^2))
  rw [eval_neg, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_pow, eval_X] at ht
  refine ⟨e*d*t + x, ?_, by rw [add_sub_cancel_right, mul_assoc]; exact dvd_mul_right ..⟩
  rw [eq]
  linear_combination e * d^2 * ht

lemma smooth (hc : contracts p B) (q : B[X]) (x : B)
    (hx : p * ((derivative q).eval x)^2 ∣ q.eval x) :
    ∃ y, q.eval y = 0 ∧ (p:B) ∣ y-x := by
  obtain ⟨a, ha⟩ := hx
  rw [mul_right_comm] at ha
  obtain ⟨y, hy, hy'⟩ := correct q x _ ha (by
    intro g
    simpa [mul_assoc] using hc.affine (-1) (C a * g))
  exact ⟨y, hy, dvd_trans (dvd_mul_right ..) hy'⟩

lemma ei_unit (hc : contracts p B) (z : B) : IsUnit (1 + p*z) := by
  obtain ⟨x, hx⟩ := hc.affine 1 (- (C z * X))
  rw [eval_neg, eval_mul, eval_C, eval_X] at hx
  exact isUnit_iff_exists_inv.mpr ⟨x, by linear_combination hx⟩

lemma hen (hc : contracts p B) [IsLocalRing B] (hp : ¬ IsUnit (p:B))
    (ha : Deep.IsAIC (B ⧸ Ideal.span {(p:B)})) : HenselianLocalRing B := by
  refine ⟨?_⟩
  intro q hm x hx hd
  let I := Ideal.span {(p:B)}
  let g := Ideal.Quotient.mk I
  let f := Ideal.Quotient.lift I (residue B)
    (show I ≤ RingHom.ker (residue B) from (Ideal.span_singleton_le_iff_mem _).mpr
      ((residue_eq_zero_iff _).mpr hp))
  obtain ⟨y, hy, hy'⟩ := ha.lift_root (RingHom.ker_isPrime f) (hm.map g) (g x) (by
    rw [eval_map_apply]
    exact (residue_eq_zero_iff _).mpr hx)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [eval_map_apply] at hy
  have rey : residue B y = residue B x :=
    sub_eq_zero.mp ((map_sub f (g y) (g x)).symm.trans hy')
  have u : IsUnit ((derivative q).eval y) := by
    rw [← isUnit_map_iff (residue B), ← eval_map_apply, rey, eval_map_apply]
    exact hd.map _
  obtain ⟨z, hz, hz'⟩ := hc.smooth q y (by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    obtain ⟨b, rfl⟩ := (u.pow 2).dvd (a := a)
    exact ⟨b, ha.trans (mul_assoc ..).symm⟩)
  refine ⟨z, hz, (residue_eq_zero_iff _).mp ?_⟩
  rw [map_sub, ← rey, ← map_sub]
  have t := map_dvd (residue B) hz'
  rwa [(residue_eq_zero_iff _).mpr hp, zero_dvd_iff] at t

lemma hen_eta (hc : contracts p B) (h : ValPair p B) :
    HenselianLocalRing (Loc p B) := by
  have := h.local_eta
  refine ⟨?_⟩
  intro q hm x hx hd
  obtain ⟨e, he⟩ := (hd.pow 2).dvd (a := q.eval x)
  rw [mul_comm] at he
  have en : ¬ IsUnit e := fun u ↦ hx (he.symm ▸ u.mul (hd.pow 2))
  obtain ⟨y, hy, hy'⟩ := correct q x e he (by
    intro g
    obtain ⟨d, rfl⟩ := (unit_loc p B).dvd (a := e)
    have m : C d * g ∈ lifts (PairJ p B) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_C_mul]
      exact h.mem_of_nunit (fun u ↦ en ((unit_loc ..).mul (isUnit_of_mul_isUnit_left u)))
    obtain ⟨g', eg⟩ := m
    obtain ⟨t, ht⟩ := hc.affine (-1) g'
    refine ⟨PairJ p B t, ?_⟩
    have s := congrArg (PairJ p B) ht
    change g'.map _ = _ at eg
    rwa [map_add, map_neg, map_one, map_mul, map_natCast, ← eval_map_apply,
      eg, eval_mul, eval_C, ← mul_assoc] at s)
  exact ⟨y, hy, fun u ↦ en (isUnit_of_dvd_unit hy' u)⟩

end contracts

def quotAIC (p : ℕ) (B : Type) [CommRing B] : Prop :=
  ∀ (T : Type) [CommRing T] (g : B →+* T), Surjective g → IsNilpotent (p : T) → Deep.IsAIC T

lemma quotAIC.approx (h : quotAIC p B)
    (q : B[X]) (hm : q.Monic) (hd : q.natDegree ≠ 0) (n : ℕ) :
    ∃ x, (p:B)^n ∣ q.eval x := by
  let I := Ideal.span {(p:B)^n}
  let g := Ideal.Quotient.mk I
  have nil : IsNilpotent (p : B ⧸ I) := by
    refine ⟨n, ?_⟩
    rw [← map_natCast g, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have : ∃ x, (q.map g).eval x = 0 := by
    cases subsingleton_or_nontrivial (B ⧸ I)
    · exact ⟨0, Subsingleton.elim ..⟩
    · exact h _ g Ideal.Quotient.mk_surjective nil _ (hm.map g)
        ((hm.natDegree_map _).trans_ne hd)
  obtain ⟨x, hx⟩ := this
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [eval_map_apply] at hx
  exact ⟨x, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)⟩

lemma quotAIC.roots (h : quotAIC p B) (hc : contracts p B)
    [Nontrivial (Loc p B)] : hasRoots p B := by
  intro q hm hd sep
  rw [← MixedTate.BG.Refine.sep_map hm] at sep
  obtain ⟨n, c, eq⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (p:B)).mp sep
  obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q (derivative q)
    le_rfl le_rfl (.inl hd)
  obtain ⟨x, approx⟩ := h.approx q hm hd (n+n+1)
  have d : (derivative q).eval x ∣ (p:B)^n := by
    obtain ⟨z, ez⟩ := dvd_trans (pow_dvd_pow (p:B) (show n+1 ≤ n+n+1 by omega)) approx
    replace e := congrArg (Polynomial.eval x) e
    rw [eval_add, eval_mul, eval_mul, eval_C, ez, pow_succ] at e
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hc.ei_unit (-(z * a.eval x * c)))
    refine ⟨b.eval x * c * u, ?_⟩
    linear_combination - ((p:B)^n) * hu + u * eq - u * c * e
  rw [pow_succ', pow_add, ← sq] at approx
  obtain ⟨y, hy, -⟩ := hc.smooth q x
    (dvd_trans (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd d _)) approx)
  exact ⟨y, hy⟩

structure StrictPair (p : ℕ) (B : Type) [CommRing B] : Prop extends ValPair p B where
  [hen : HenselianLocalRing B]
  [hen' : HenselianLocalRing (Loc p B)]
  closed : IsAlgClosed (ResidueField B)
  closed' : IsAlgClosed (ResidueField (Loc p B))

variable {R : Type} [CommRing R]

lemma Post.strict (P : Post R p) : StrictPair p P.B where
  nunit := P.nunit
  inj := P.injective
  test := P.test
  closed := P.closed
  closed' := P.closed'

lemma Ground.char_target (g : Ground R p) {T : Type} [CommRing T] [Nontrivial T]
    (f : R →+* T) (up : IsUnit (p:T)) : CharZero T := by
  have := g.charZero
  have inj : Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra nx
    obtain ⟨n, hn⟩ := g.cofinal nx
    exact (up.pow n).ne_zero (by simpa [hx] using map_dvd f hn)
  exact ⟨fun a b e ↦ Nat.cast_injective (R := R) (inj (by simpa using e))⟩

lemma quotAIC.special [IsLocalRing B] (h : quotAIC p B) (hp : ¬ IsUnit (p:B)) :
    IsAlgClosed (ResidueField B) := by
  rw [← Deep.IsAIC.iff_isAlgClosed]
  exact h _ (residue B) residue_surjective
    (by rw [← map_natCast (residue B), (residue_eq_zero_iff _).mpr hp]; exact IsNilpotent.zero)

lemma ValPair.strict (hv : ValPair p B) (g : Ground R p) (f : R →+* B)
    (hc : contracts p B) (hr : hasRoots p B) : StrictPair p B := by
  have := hv.local_eta
  have := hv.local_B
  have := g.char_target ((residue (Loc p B)).comp ((PairJ p B).comp f))
    (unit_map (residue (Loc p B)) (unit_loc ..))
  have ha := hv.aic_of_roots hr
  have qa : quotAIC p B := hv.aic_quot ha
  have := hc.hen hv.nunit (qa _ _ Ideal.Quotient.mk_surjective
    (by rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem.mpr
         (Ideal.mem_span_singleton.mpr dvd_rfl)]; exact IsNilpotent.zero))
  have := hc.hen_eta hv
  exact ⟨hv, qa.special hv.nunit, hv.closed_of_aic ha⟩

lemma StrictPair.aic (s : StrictPair p B) : quotAIC p B :=
  have := s.hen'
  have := s.closed'
  s.toValPair.aic_quot s.toValPair.aic_of_closed

section Transfer

variable {T : Type} [CommRing T]

/-- Surjective mod p. -/
def isPDense (p : ℕ) (f : B →+* T) : Prop :=
  ∀ z, ∃ x, (p:T) ∣ z - f x

lemma isPDense.pow {f : B →+* T} (d : isPDense p f) (n : ℕ) (z : T) :
    ∃ x, (p:T)^n ∣ z - f x := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, e⟩ := ih
    obtain ⟨w, r, h⟩ := d y
    refine ⟨x + p^n*w, r, ?_⟩
    rw [map_add, map_mul, map_pow, map_natCast, ← sub_sub, e, pow_succ]
    rw [← mul_sub, h, mul_assoc]

lemma isPDense.transfer_aic {f : B →+* T} (d : isPDense p f)
    (qa : quotAIC p B) : quotAIC p T := by
  intro S _ g sg nil
  refine qa _ (g.comp f) ?_ nil
  obtain ⟨n, hn⟩ := nil
  intro z
  obtain ⟨z, rfl⟩ := sg z
  obtain ⟨x, hx⟩ := d.pow n z
  have hx' := map_dvd g hx
  rw [map_pow, map_natCast, hn, zero_dvd_iff, map_sub, sub_eq_zero] at hx'
  exact ⟨x, hx'.symm⟩

lemma valPair_of_comparable (hp : ¬ IsUnit (p:B)) (inj : Injective (PairJ p B))
    (h : ∀ (x : B) (n : ℕ), (p:B)^n ∣ x ∨ x ∣ (p:B)^n) :
    ValPair p B := by
  refine ⟨hp, inj, ?_⟩
  intro z
  obtain ⟨⟨x, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p:B)) z
  change z * PairJ p B ((p:B)^n) = PairJ p B x at e
  have u : IsUnit (PairJ p B ((p:B)^n)) := by
    rw [map_pow, map_natCast]
    exact (unit_loc ..).pow n
  rcases h x n with ⟨w, rfl⟩ | ⟨w, d⟩
  · rw [map_mul, mul_comm _ (PairJ p B w)] at e
    exact .inl ⟨w, u.mul_right_cancel e.symm⟩
  · refine .inr ⟨w, u.mul_right_cancel ?_⟩
    rw [one_mul, mul_assoc, e, mul_comm, ← map_mul, ← d]

lemma isPDense.transfer_pair {f : B →+* T} (d : isPDense p f)
    (h : ValPair p B) (hp : ¬ IsUnit (p:T)) (inj : Injective (PairJ p T))
    (hc : contracts p T) : ValPair p T := by
  apply valPair_of_comparable hp inj
  intro z n
  obtain ⟨x, w, e⟩ := d.pow (n+1) z
  rw [sub_eq_iff_eq_add, pow_succ, mul_assoc] at e
  rcases h.dvd_or_dvd x (p^n) (by rw [map_pow, map_natCast]; exact (unit_loc ..).pow _) with
    ⟨r, m⟩ | ⟨r, m⟩
  · left
    rw [e, m, map_mul, map_pow, map_natCast, ← mul_add]
    exact dvd_mul_right ..
  · right
    replace m := congrArg f m
    rw [map_pow, map_natCast, map_mul] at m
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hc.ei_unit (w * f r))
    refine ⟨f r * u, ?_⟩
    rw [e]
    linear_combination - ((p:T)^n) * hu + u * m

lemma Post.transfer (P : Post R p) (g : Ground R p)
    (f : P.B →+* T) (d : isPDense p f)
    (hp : ¬ IsUnit (p:T)) (inj : Injective (PairJ p T))
    (hc : contracts p T) : StrictPair p T := by
  have h := d.transfer_pair P.strict.toValPair hp inj hc
  have := h.nontrivial_eta
  exact h.strict g (f.comp (algebraMap R P.B)) hc
    ((d.transfer_aic P.strict.aic).roots hc)

end Transfer

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
