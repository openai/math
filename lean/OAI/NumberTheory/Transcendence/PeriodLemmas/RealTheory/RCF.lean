module

public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Real closed field and valuation facts for Corollary 1.4

We use the classical Galois/Sylow argument for absolute Galois group
order at most two. Gives the control of polynomials needed
in valuative parts of the proof.
-/

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory

open Polynomial IntermediateField Module

variable {R : Type*} [Field R]

private lemma no_root {p : R[X]} (hp : Irreducible p) (hd : 1 < p.natDegree) (x : R) :
    ¬ p.IsRoot x := by
  intro h
  have e := (irreducible_X_sub_C x).dvd_symm hp (dvd_iff_isRoot.mpr h)
  exact hd.not_ge (by simpa using natDegree_le_of_dvd e (X_sub_C_ne_zero x))

private lemma quadratic_shape [CharZero R] {p : R[X]} (hp : Irreducible p)
    (hm : p.Monic) (hd : p.natDegree = 2) :
    ∃ a b : R, p = (X - C a)^2 + C b ∧ ¬IsSquare (-b) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : R, p = (X - C a)^2 + C b := by
    let a := -(p.coeff 1)/2
    have e : p.coeff 1 = -(a + a) := by dsimp [a]; ring
    refine ⟨a, p.coeff 0 - a^2, ?_⟩
    have u := hm.coeff_natDegree
    rw [hd] at u
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, u, e, map_sub, map_neg, map_add,
      map_pow, map_one]
    ring
  refine ⟨a, b, rfl, fun ⟨x, hx⟩ => no_root hp (by omega) (x+a) ?_⟩
  simp [IsRoot, sq, ← hx]

variable (E : Type*) [Field E] [Algebra R E] [FiniteDimensional R E]

private lemma generator [CharZero R] :
    ∃ x : E, Irreducible (minpoly R x) ∧ (minpoly R x).Monic ∧
      (minpoly R x).natDegree = finrank R E := by
  let b := Field.powerBasisOfFiniteOfSeparable R E
  have h := Algebra.IsIntegral.isIntegral (R := R) b.gen
  exact ⟨_, minpoly.irreducible h, minpoly.monic h, b.natDegree_minpoly.trans b.finrank.symm⟩

private lemma impossible_two [CharZero R] (hs : ∀ x : R, IsSquare x) (hd : finrank R E = 2) :
    False :=
  let ⟨_, hi, hm, he⟩ := generator (R := R) E
  let ⟨_, _, _, h⟩ := quadratic_shape hi hm (he.trans hd)
  h (hs _)

variable [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [FiniteDimensional R E] in
private lemma quadratic_lift (x : E) (a b : R) (hb : 0 < b)
    (hx : (x - algebraMap R E a)^2 + algebraMap R E b = 0) :
    IsSquare x := by
  obtain ⟨c, hc, hc'⟩ : ∃ c, a^2 + b = c^2 ∧ 0 ≤ c :=
    let ⟨d, h⟩ := IsSquare.of_nonneg (add_nonneg (sq_nonneg a) hb.le)
    ⟨|d|, by rw [sq_abs, h, sq], abs_nonneg d⟩
  have hn : 0 < 2 * (c + a) := by nlinarith
  have e : x = (x + algebraMap R E c)^2 / algebraMap R E (2 * (c+a)) := by
    rw [eq_div_iff ((_root_.map_ne_zero _).mpr hn.ne')]
    replace hc := congrArg (algebraMap R E) hc
    simp only [map_add, map_mul, map_ofNat, map_pow] at *
    linear_combination -hx + hc
  rw [e]
  exact (IsSquare.sq _).div ((IsSquare.of_nonneg hn.le).map _)

private lemma all_square (hd : finrank R E = 2) (x : E) : IsSquare x := by
  let A := (algebraMap R E).fieldRange
  have lift (z : E) (hz : z ∉ A) : IsSquare z := by
    have h := Algebra.IsIntegral.isIntegral (R := R) z
    have hn : (minpoly R z).natDegree = 2 := by
      have := minpoly.natDegree_le (A := R) z
      have := minpoly.natDegree_pos h
      have := mt minpoly.natDegree_eq_one_iff.mp hz
      omega
    obtain ⟨a,b,he,hb⟩ := quadratic_shape (minpoly.irreducible h) (minpoly.monic h) hn
    exact quadratic_lift E z a b
      (lt_of_not_ge fun hb' => hb (IsSquare.of_nonneg (neg_nonneg.mpr hb')))
      (by simpa [he] using minpoly.aeval R z)
  by_cases hx : x ∈ A
  · by_cases h0 : x = 0
    · simp [h0]
    obtain ⟨y, _, _, he⟩ := generator (R := R) E
    have hy : y ∉ A := mt minpoly.natDegree_eq_one_iff.mpr (by omega)
    have : x*y ∉ A := fun h => hy (by simpa [h0] using A.div_mem h hx)
    simpa [(ne_of_mem_of_not_mem (A.zero_mem) hy).symm] using (lift _ this).div (lift y hy)
  exact lift _ hx

variable [IsGalois R E]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private lemma peel {n : ℕ} (hd : finrank R E = 2^(n+1)) :
    ∃ F : IntermediateField R E, finrank R F = 2 ∧ finrank F E = 2^n := by
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := n)
    (G := Gal(E/R)) (by rw [IsGalois.card_aut_eq_finrank, hd, pow_succ]; simp)
  have h : finrank (fixedField H) E = 2^n := (finrank_fixedField_eq_card H).trans hH
  refine ⟨_, mul_right_cancel₀ (show (2:ℕ)^n ≠ 0 by simp) ?_, h⟩
  rw [← pow_succ', ← hd, ← h, finrank_mul_finrank]

private lemma galois_pow : ∃ n : ℕ, finrank R E = 2^n := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 Gal(E/R)))
  let H := P.1
  have e : finrank R (fixedField H) = H.index := by
    refine mul_left_cancel₀ (Nat.card_pos (α := H)).ne' ?_
    rw [H.card_mul_index, mul_comm, ← finrank_fixedField_eq_card, finrank_mul_finrank,
      IsGalois.card_aut_eq_finrank]
  obtain ⟨x, hi, _, hd⟩ := generator (R := R) (fixedField H)
  have ho : Odd (minpoly R x).natDegree := by
    rw [hd,e]; exact Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp P.not_dvd_index)
  obtain ⟨z, hz⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  have he : H.index = 1 := by
    have hp : 0 < finrank R (fixedField H) := finrank_pos
    by_contra h
    exact no_root hi (by omega) _ hz
  rw [← IsGalois.card_aut_eq_finrank, ← H.card_mul_index, he, mul_one]
  exact IsPGroup.iff_card.mp P.isPGroup'

private lemma galois_two : finrank R E ≤ 2 := by
  obtain ⟨(_|_|n), hd⟩ := galois_pow (R := R) E
  · rw [hd]; decide
  · rw [hd]; decide
  obtain ⟨F, hdF, hd'⟩ := peel E hd
  obtain ⟨L, hdL, _⟩ := peel E hd'
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap R F).injective
  exact (impossible_two L (all_square F hdF) hdL).elim

private lemma shape {p : R[X]} (hp : Irreducible p) (hm : p.Monic) :
    (∃ a : R, p = X - C a) ∨ (∃ a b : R, 0 < b ∧ p = (X - C a)^2 + C b) := by
  obtain ⟨x, hx⟩ := (IsSplittingField.splits p.SplittingField p).exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  have hi := Algebra.IsIntegral.isIntegral (R := R) x
  have : IsGalois R p.SplittingField := {}
  have hd : p.natDegree ≤ 2 :=
    (natDegree_le_of_dvd ((minpoly.irreducible hi).dvd_symm hp
      (minpoly.dvd R x (by rwa [aeval_def, ← eval_map]))) (minpoly.ne_zero hi)).trans
      ((minpoly.natDegree_le x).trans (galois_two p.SplittingField))
  rcases hd.lt_or_eq with hd | hd
  · have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    exact .inl ⟨-p.coeff 0, by simpa using hm.eq_X_add_C (by omega)⟩
  obtain ⟨a,b,e,h⟩ := quadratic_shape hp hm hd
  exact .inr ⟨a,b,lt_of_not_ge fun h' => h (IsSquare.of_nonneg (neg_nonneg.mpr h')), e⟩

public theorem rcf_poly_induction {P : R[X] → Prop}
    (const : ∀ a, P (C a))
    (lin : ∀ a, P (X - C a))
    (quad : ∀ a b, 0 < b → P ((X - C a)^2 + C b))
    (mul : ∀ p q, P p → P q → P (p*q)) (p : R[X]) :
    P p := by
  have unit (u : R[X]) (hu : IsUnit u) : P u :=
    let ⟨a,_,h⟩ := Polynomial.isUnit_iff.mp hu
    h ▸ const a
  refine WfDvdMonoid.induction_on_irreducible p (by simpa using const 0) unit ?_
  intro q r _ hr hq
  refine mul _ _ ?_ hq
  classical
  have ha := associated_normalize r
  obtain ⟨u,e⟩ := ha.symm
  rw [← e]
  refine mul _ _ ?_ (unit _ u.isUnit)
  rcases shape (ha.irreducible hr) (monic_normalize hr.ne_zero) with
      ⟨a,h⟩ | ⟨a,b,hb,h⟩
  · rw [h]; exact lin a
  rw [h]; exact quad a b hb

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

public theorem real_algebraic (A : Subfield K) [IsRealClosed A] {x : K}
    (hx : IsAlgebraic A x) : x ∈ A := by
  have hi := hx.isIntegral
  have e := minpoly.aeval A x
  rcases shape (minpoly.irreducible hi) (minpoly.monic hi) with ⟨a,h⟩ | ⟨a,b,hb,h⟩
  · have : x = a := by simpa [h, sub_eq_zero] using! e
    exact this ▸ a.property
  have : (x - (a:K))^2 + (b:K) = 0 := by simpa [h] using! e
  exact False.elim ((add_pos_of_nonneg_of_pos (sq_nonneg _) (show (0:K) < b from hb)).ne' this)

-- We need inheritance when A is relatively closed only *within* a larger subfield.
public theorem subfield_rcf {A B : Subfield K} [IsRealClosed B] (h : A ≤ B)
    (hc : ∀ x ∈ B, IsAlgebraic A x → x ∈ A) : IsRealClosed A := by
  let i := Subfield.inclusion h
  have lifts {p : A[X]} (hp : p ≠ 0) (hb : ∃ x, (p.map i).IsRoot x) : ∃ x, p.IsRoot x := by
    obtain ⟨x,hx⟩ := hb
    have e : aeval (x:K) p = 0 := by
      rw [aeval_def, show algebraMap A K = B.subtype.comp i from rfl, ← eval₂_map]
      rw [← eval_map, show (x:K) = B.subtype x from rfl, eval_map_apply, hx, map_zero]
    let a : A := ⟨x, hc _ x.property ⟨p,hp,e⟩⟩
    exact ⟨a, by rwa [show x = i a from Subtype.ext rfl, IsRoot, eval_map_apply, map_eq_zero] at hx⟩
  refine IsRealClosed.of_linearOrderedField ?_ ?_
  · intro a ha
    obtain ⟨x,hx⟩ := IsSquare.of_nonneg (show 0 ≤ i a from ha)
    obtain ⟨y,hy⟩ := lifts (p := X^2 - C a) ((monic_X_pow_sub_C _ (by decide)).ne_zero)
      ⟨x, by simp [IsRoot, hx, sq]⟩
    exact ⟨y, (by simpa [IsRoot, sq, sub_eq_zero] using hy : y*y = a).symm⟩
  intro p hp
  exact lifts (fun h => by simp [h] at hp) (IsRealClosed.exists_isRoot_of_odd_natDegree
    (by simpa using hp))

end OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory

/-! ### A valuation vocabulary

Throughout we work concretely in one ordered field; at each scale
elements can be bounded (valuation ring) or tiny (maximal ideal).
Firm means not tiny (no upper bound). A radius is a positive firm
element; tiny means smaller than every radius in absolute value.
-/

structure Scale (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  ring : Subring K
  mono : ∀ {x y : K}, |x| ≤ |y| → y ∈ ring → x ∈ ring

namespace Scale

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (S : Scale K)

def Bnd (x : K) := x ∈ S.ring

def Firm (x : K) := x ≠ 0 ∧ S.Bnd x⁻¹

def Rad (x : K) := 0 < x ∧ S.Firm x

def Tiny (x : K) := ¬ S.Firm x

def Near (x y : K) := S.Tiny (x - y)

def Small (A : Subfield K) := ∀ ⦃x⦄, x ∈ A → S.Bnd x

lemma zero : S.Bnd 0 := S.ring.zero_mem

lemma one : S.Bnd 1 := S.ring.one_mem

lemma nat (n : ℕ) : S.Bnd (n:K) := natCast_mem _ n

lemma int (z : ℤ) : S.Bnd (z:K) := intCast_mem _ z

lemma firm_one : S.Firm 1 := ⟨one_ne_zero, by rw [inv_one]; exact S.one⟩

lemma rad_one : S.Rad 1 := ⟨one_pos, S.firm_one⟩

lemma tiny_zero : S.Tiny 0 := fun h => h.1 rfl

@[refl] lemma refl (x : K) : S.Near x x := by simpa [Near] using S.tiny_zero

variable {S} {x y a b r : K}

lemma Bnd.of_abs (hy : S.Bnd y) (h : |x| ≤ |y|) : S.Bnd x := S.mono h hy

lemma Bnd.of_le (hy : S.Bnd y) (h : |x| ≤ y) : S.Bnd x := hy.of_abs (h.trans (le_abs_self _))

lemma Bnd.of_nonneg (hy : S.Bnd y) (hx : 0 ≤ x) (h : x ≤ y) : S.Bnd x :=
  hy.of_le (by rwa [abs_of_nonneg hx])

lemma Bnd.abs (hx : S.Bnd x) : S.Bnd |x| := hx.of_abs (by simp)

lemma Bnd.add (hx : S.Bnd x) (hy : S.Bnd y) : S.Bnd (x + y) := S.ring.add_mem hx hy

lemma Bnd.neg (hx : S.Bnd x) : S.Bnd (-x) := S.ring.neg_mem hx

lemma Bnd.sub (hx : S.Bnd x) (hy : S.Bnd y) : S.Bnd (x - y) := S.ring.sub_mem hx hy

lemma Bnd.mul (hx : S.Bnd x) (hy : S.Bnd y) : S.Bnd (x*y) := S.ring.mul_mem hx hy

lemma Bnd.pow (hx : S.Bnd x) (n : ℕ) : S.Bnd (x^n) := S.ring.pow_mem hx _

lemma Bnd.div (hx : S.Bnd x) (hy : S.Firm y) : S.Bnd (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.2

lemma bnd_sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, S.Bnd (f i)) :
    S.Bnd (∑ i ∈ s, f i) := S.ring.sum_mem h

lemma Bnd.inv (hx : S.Bnd x) (h : x ≠ 0) : S.Firm x⁻¹ :=
  ⟨inv_ne_zero h, by rwa [inv_inv]⟩

lemma Firm.ne (hx : S.Firm x) : x ≠ 0 := hx.1

lemma Firm.inv (hx : S.Firm x) : S.Bnd x⁻¹ := hx.2

lemma Firm.of_abs (hx : S.Firm x) (h : |x| ≤ |y|) : S.Firm y :=
  ⟨abs_pos.mp ((abs_pos.mpr hx.ne).trans_le h), hx.inv.of_abs (by
    rw [abs_inv, abs_inv]; simpa using one_div_le_one_div_of_le (abs_pos.mpr hx.ne) h)⟩

lemma Firm.mul (hx : S.Firm x) (hy : S.Firm y) : S.Firm (x*y) :=
  ⟨mul_ne_zero hx.ne hy.ne, by rw [mul_inv]; exact hx.inv.mul hy.inv⟩

lemma Firm.div (hx : S.Firm x) (hy : S.Bnd y) (hn : y ≠ 0) : S.Firm (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul (hy.inv hn)

lemma Firm.abs (hx : S.Firm x) : S.Rad |x| :=
  ⟨abs_pos.mpr hx.ne, hx.of_abs (by simp)⟩

lemma Rad.pos (hx : S.Rad x) : 0 < x := hx.1

lemma Rad.firm (hx : S.Rad x) : S.Firm x := hx.2

lemma Rad.mono (hx : S.Rad x) (h : x ≤ y) : S.Rad y :=
  ⟨hx.pos.trans_le h, hx.firm.of_abs (by rw [abs_of_pos hx.pos]; exact h.trans (le_abs_self _))⟩

lemma Rad.min (hx : S.Rad x) (hy : S.Rad y) : S.Rad (min x y) := by
  rcases min_choice x y with e|e <;> rwa [e]

lemma Rad.mul (hx : S.Rad x) (hy : S.Rad y) : S.Rad (x*y) :=
  ⟨mul_pos hx.pos hy.pos, hx.firm.mul hy.firm⟩

lemma Rad.div (hx : S.Rad x) (hy : S.Bnd y) (hp : 0 < y) : S.Rad (x/y) :=
  ⟨div_pos hx.pos hp, hx.firm.div hy hp.ne'⟩

variable (S) in
lemma num (n : ℕ) [n.AtLeastTwo] : S.Bnd ofNat(n) := S.nat n

variable (S) in
lemma rat (q : ℚ) : S.Bnd (q:K) := by
  rw [Rat.cast_def]
  exact (S.int _).div (S.rad_one.mono (by exact_mod_cast q.den_pos)).firm

lemma Rad.half (hx : S.Rad x) : S.Rad (x/2) := hx.div (S.num _) two_pos

lemma Tiny.abs_lt (hx : S.Tiny x) (hr : S.Rad r) : |x| < r :=
  lt_of_not_ge fun h => hx (hr.firm.of_abs (by rwa [abs_of_pos hr.pos]))

lemma Tiny.lt (hx : S.Tiny x) (hr : S.Rad r) : x < r :=
  (le_abs_self x).trans_lt (hx.abs_lt hr)

lemma Tiny.bnd (hx : S.Tiny x) : S.Bnd x :=
  S.one.of_le (hx.abs_lt S.rad_one).le

lemma tiny (h : ∀ r, S.Rad r → |x| ≤ r) : S.Tiny x :=
  fun hf => (half_lt_self hf.abs.pos).not_ge (h _ hf.abs.half)

lemma Tiny.of_abs (hy : S.Tiny y) (h : |x| ≤ |y|) : S.Tiny x :=
  fun hf => hy (hf.of_abs h)

lemma Tiny.of_le (hy : S.Tiny y) (h : |x| ≤ y) : S.Tiny x :=
  hy.of_abs (h.trans (le_abs_self _))

lemma Tiny.neg (hx : S.Tiny x) : S.Tiny (-x) := hx.of_abs (by simp)

lemma Tiny.abs (hx : S.Tiny x) : S.Tiny |x| := hx.of_abs (by simp)

lemma Tiny.add (hx : S.Tiny x) (hy : S.Tiny y) : S.Tiny (x+y) :=
  tiny fun _ hr => (abs_add_le _ _).trans (by linarith [hx.abs_lt hr.half, hy.abs_lt hr.half])

lemma Tiny.sub (hx : S.Tiny x) (hy : S.Tiny y) : S.Tiny (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Tiny.mul (hx : S.Tiny x) (hy : S.Bnd y) : S.Tiny (x*y) := by
  intro h
  have hn := right_ne_zero_of_mul h.ne
  exact hx (by simpa [hn] using h.div hy hn)

lemma Tiny.mul_left (hx : S.Tiny x) (hy : S.Bnd y) : S.Tiny (y*x) := by
  rw [mul_comm]; exact hx.mul hy

lemma Tiny.div (hx : S.Tiny x) (hy : S.Firm y) : S.Tiny (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

lemma tiny_sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, S.Tiny (f i)) :
    S.Tiny (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Tiny.add) S.tiny_zero h

lemma Near.tiny (h : S.Near x a) : S.Tiny (x-a) := h

@[symm] lemma Near.symm (h : S.Near x a) : S.Near a x := by
  simpa [Near] using h.tiny.neg

lemma Near.trans (h : S.Near x a) (h' : S.Near a b) : S.Near x b := by
  simpa [Near] using h.tiny.add h'.tiny

lemma Near.add (hx : S.Near x a) (hy : S.Near y b) : S.Near (x+y) (a+b) := by
  simpa [Near, add_sub_add_comm x y] using hx.tiny.add hy.tiny

lemma Near.neg (hx : S.Near x a) : S.Near (-x) (-a) := by
  simpa [Near, sub_eq_add_neg, add_comm] using hx.symm.tiny

lemma Near.sub (hx : S.Near x a) (hy : S.Near y b) : S.Near (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

lemma Near.bnd (hx : S.Near x a) (ha : S.Bnd a) : S.Bnd x := by
  simpa using hx.tiny.bnd.add ha

lemma Near.of_tiny (hx : S.Near x a) (ha : S.Tiny a) : S.Tiny x := by
  simpa using hx.tiny.add ha

lemma Near.firm (hx : S.Near x a) (ha : S.Firm a) : S.Firm x :=
  by_contra fun h => hx.symm.of_tiny h ha

lemma Near.rad (hx : S.Near x a) (ha : S.Rad a) : S.Rad x :=
  ⟨sub_lt_self_iff _ |>.mp (hx.symm.tiny.lt ha), hx.firm ha.firm⟩

lemma Near.mul_right (hx : S.Near x a) (hy : S.Bnd y) : S.Near (x*y) (a*y) := by
  simpa [Near, sub_mul] using hx.tiny.mul hy

lemma Near.mul_left (hx : S.Near x a) (hy : S.Bnd y) : S.Near (y*x) (y*a) := by
  simpa [Near, mul_sub] using hx.tiny.mul_left hy

lemma Near.mul (hx : S.Near x a) (hy : S.Near y b) (ha : S.Bnd a) (hb : S.Bnd b) :
    S.Near (x*y) (a*b) :=
  (hx.mul_right (hy.bnd hb)).trans (hy.mul_left ha)

lemma Near.inv (hx : S.Near x a) (ha : S.Firm a) : S.Near x⁻¹ a⁻¹ := by
  have h := hx.firm ha
  unfold Near
  rw [inv_sub_inv' h.ne ha.ne]
  exact (hx.symm.tiny.mul_left h.inv).mul ha.inv

lemma near_sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, S.Near (f i) (g i)) :
    S.Near (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Near, ← Finset.sum_sub_distrib]
  exact tiny_sum h

variable {A : Subfield K}

lemma Small.bnd (h : S.Small A) (hx : x ∈ A) : S.Bnd x := h hx

lemma Small.firm (h : S.Small A) (hx : x ∈ A) (hne : x ≠ 0) : S.Firm x :=
  ⟨hne, h (A.inv_mem hx)⟩

lemma Small.zero (h : S.Small A) (hx : x ∈ A) (ht : S.Tiny x) : x = 0 :=
  by_contra fun hn => ht (h.firm hx hn)

lemma Small.eq (h : S.Small A) (hx : x ∈ A) (hy : y ∈ A) (hn : S.Near x y) : x = y :=
  sub_eq_zero.mp (h.zero (A.sub_mem hx hy) hn)

open Polynomial

lemma Small.poly (h : S.Small A) (hx : S.Bnd x) (p : A[X]) : S.Bnd (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (h a.property).mul (hx.pow _)

lemma Small.alg_firm (h : S.Small A) (hx : IsAlgebraic A x) (hn : x ≠ 0) : S.Firm x := by
  by_contra ht
  change S.Tiny x at ht
  have he := minpoly.aeval A x
  rw [← X_mul_divX_add (minpoly A x), map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq]
    at he
  exact (ht.mul (h.poly ht.bnd (minpoly A x).divX)).neg (he.symm ▸
    h.firm ((minpoly A x).coeff 0).property
      (fun h0 => minpoly.coeff_zero_ne_zero hx.isIntegral hn (Subtype.ext h0)))

lemma Small.alg (h : S.Small A) (hx : IsAlgebraic A x) : S.Bnd x := by
  by_cases h0 : x = 0
  · exact h0 ▸ S.zero
  simpa using (h.alg_firm hx.inv (inv_ne_zero h0)).inv

variable (S) in
lemma small_bot : S.Small (⊥ : Subfield K) := by
  intro x hx
  obtain ⟨q,rfl⟩ := (show (⊥ : Subfield K) ≤ (Rat.castHom K).fieldRange from bot_le) hx
  simpa using S.rat q

structure Panel (S : Scale K) (B A : Subfield K) : Prop where
  le : A ≤ B
  small : S.Small A
  snap : ∀ ⦃x⦄, x ∈ B → S.Bnd x → ∃ y ∈ A, S.Near x y

open IntermediateField

variable {B : Subfield K}

lemma panel [IsRealClosed B] {Z : Subfield K} (hz : S.Small Z) (hi : Z ≤ B) :
    ∃ A, Z ≤ A ∧ S.Panel B A := by
  obtain ⟨A, hzA, hmax⟩ := zorn_le_nonempty₀ {A | S.Small A ∧ A ≤ B} (by
    intro c hc hd a ha
    have : Nonempty c := ⟨⟨a,ha⟩⟩
    refine ⟨⨆ i : c, i.val, ⟨?_, iSup_le fun i => (hc i.property).2⟩,
      fun y hy => le_iSup (fun i : c => i.val) ⟨y,hy⟩⟩
    intro x hx
    obtain ⟨i,hi'⟩ := (Subfield.mem_iSup_of_directed hd.directedOn.directed_val).mp hx
    exact (hc i.property).1 hi') Z ⟨hz,hi⟩
  have h : S.Small A := hmax.1.1
  have hAB : A ≤ B := hmax.1.2
  have step (x : K) (hx : x ∈ B) (he : S.Small (adjoin A {x}).toSubfield) : x ∈ A := by
    let F := B.toIntermediateField (K := A) (fun a => hAB a.property)
    have hi' : adjoin A {x} ≤ F := adjoin_simple_le_iff.mpr hx
    exact hmax.2 ⟨he, hi'⟩ (fun y hy => (adjoin A {x}).algebraMap_mem (⟨y,hy⟩ : A))
      (mem_adjoin_simple_self _ _)
  have : IsRealClosed A := by
    refine subfield_rcf hAB fun x hx halg => step x hx ?_
    have := isAlgebraic_adjoin_simple halg.isIntegral
    intro y hy
    exact h.alg (((Algebra.IsIntegral.isIntegral (R := A)
      (⟨y,hy⟩ : adjoin A {x})).map (adjoin A {x}).val).isAlgebraic)
  refine ⟨A,hzA,hAB,h,?_⟩
  intro x hx xb
  by_contra! hno
  have poly (p : A[X]) : aeval x p ≠ 0 → S.Firm (aeval x p) := by
    induction p using rcf_poly_induction with
    | const a => rw [aeval_C]; exact h.firm a.property
    | lin a =>
      rw [map_sub, aeval_X, aeval_C]
      exact fun _ => by_contra (hno _ a.property)
    | quad a b hb =>
      rw [map_add, map_pow, aeval_C]
      have r : S.Rad (b:K) := ⟨hb,h.firm b.property (show (0:K) < b from hb).ne'⟩
      exact fun _ => (r.mono (le_add_of_nonneg_left (sq_nonneg _))).firm
    | mul p q hp hq =>
      rw [map_mul]
      exact fun hn => (hp (left_ne_zero_of_mul hn)).mul (hq (right_ne_zero_of_mul hn))
  refine hno x (step x hx ?_) (S.refl x)
  intro y hy
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff A y).mp hy
  by_cases e : aeval x q = 0
  · rw [e, div_zero]; exact S.zero
  exact (h.poly xb p).div (poly q e)

/-! ### Constructing scales -/

instance : LE (Scale K) := ⟨fun S T => S.ring ≤ T.ring⟩

lemma Bnd.mono (hx : S.Bnd x) {T : Scale K} (h : S ≤ T) : T.Bnd x := h hx

lemma Firm.mono (hx : S.Firm x) {T : Scale K} (h : S ≤ T) : T.Firm x :=
  ⟨hx.ne, hx.inv.mono h⟩

lemma Tiny.refine (hx : S.Tiny x) {T : Scale K} (h : T ≤ S) : T.Tiny x :=
  fun hf => hx (hf.mono h)

lemma Near.refine (hx : S.Near x a) {T : Scale K} (h : T ≤ S) : T.Near x a :=
  hx.tiny.refine h

instance : Top (Scale K) := ⟨⟨⊤,fun _ _ => trivial⟩⟩

lemma top_near : (⊤ : Scale K).Near x a ↔ x = a :=
  ⟨fun h => sub_eq_zero.mp (by_contra fun hn => h ⟨hn,trivial⟩), by rintro rfl; rfl⟩

def ofBounds (P : K → Prop) (zero : P 0) (one : P 1)
    (add : ∀ ⦃x y⦄, P x → P y → P (x+y)) (mul : ∀ ⦃x y⦄, P x → P y → P (x*y)) : Scale K where
  ring := {
    carrier := {x | ∃ a, P a ∧ |x| ≤ a}
    zero_mem' := ⟨_, zero, by simp⟩
    one_mem' := ⟨_, one, by simp⟩
    neg_mem' := fun ⟨_,ha,h⟩ => ⟨_,ha,by rwa [abs_neg]⟩
    add_mem' := fun ⟨_,ha,h⟩ ⟨_,hb,h'⟩ =>
      ⟨_, add ha hb,(abs_add_le _ _).trans (add_le_add h h')⟩
    mul_mem' := fun ⟨_,ha,h⟩ ⟨_,hb,h'⟩ =>
      ⟨_, mul ha hb, by
        rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)⟩
  }
  mono := fun h ⟨_,ha,e⟩ => ⟨_,ha,h.trans e⟩

def hull (A : Subfield K) : Scale K :=
  ofBounds (· ∈ A) A.zero_mem A.one_mem (@A.add_mem) (@A.mul_mem)

lemma hull_small (A : Subfield K) : (hull A).Small A := by
  intro x hx
  rcases le_total 0 x with h|h
  · exact ⟨_,hx,(abs_of_nonneg h).le⟩
  · exact ⟨_,A.neg_mem hx,(abs_of_nonpos h).le⟩

def arch : Scale K :=
  ofBounds (fun x => ∃ n : ℕ, x = n) ⟨0,by simp⟩ ⟨1,by simp⟩
    (by rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩; exact ⟨n+m,by simp⟩)
    (by rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩; exact ⟨n*m,by simp⟩)

lemma Bnd.exists_nat (h : arch.Bnd x) : ∃ n : ℕ, |x| ≤ n := by
  rcases h with ⟨_,⟨n,rfl⟩,h⟩
  exact ⟨_,h⟩

lemma arch_le (S : Scale K) : arch ≤ S := by
  intro x hx
  obtain ⟨n,hn⟩ := Bnd.exists_nat hx
  exact (S.nat _).of_le hn

end Scale

end OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory
