module

public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Coefficient roots for Kummer theory

For `n` invertible, a primitive `n`-th root of unity (over arbitrary
ring; primitive on all fibres). We package these hypotheses together,
in order to write untwisted Kummer theory and its applications (hyperplane
class and the projective line formula). This file proves the exactness
on stalks: roots form a cyclic group over local rings with such data,
and the `n`-th power on units is surjective in strictly henselian rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- Kummer trivialization data. The root is required to remain primitive
after any specialization to a field. -/
@[ext] structure KummerRoot (n : ℕ) (R : Type*) [CommRing R] where
  ζ : R
  pos : 0 < n
  invertible : IsUnit (n : R)
  pow_eq_one : ζ ^ n = 1
  isUnit_sub : ∀ i : ℕ, ¬ n ∣ i → IsUnit (ζ ^ i - 1)

namespace KummerRoot

variable {m n : ℕ}
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

section
variable (z : KummerRoot n R)

include z in
lemma neZero : NeZero n := ⟨z.pos.ne'⟩

lemma isPrimitiveRoot [Nontrivial R] : IsPrimitiveRoot z.ζ n := by
  refine ⟨z.pow_eq_one, fun i hi => ?_⟩
  by_contra h
  exact (z.isUnit_sub i h).ne_zero (sub_eq_zero.mpr hi)

lemma isUnit : IsUnit z.ζ := by
  rw [isUnit_iff_dvd_one, ← z.pow_eq_one]
  exact dvd_pow_self _ z.pos.ne'

def unit : Rˣ := z.isUnit.unit

@[simp] lemma val_unit : (z.unit : R) = z.ζ := rfl

lemma unit_pow : z.unit ^ n = 1 :=
  Units.ext z.pow_eq_one

def map (f : R →+* S) : KummerRoot n S where
  ζ := f z.ζ
  pos := z.pos
  invertible := by rw [← map_natCast f]; exact z.invertible.map _
  pow_eq_one := by rw [← map_pow, z.pow_eq_one, map_one]
  isUnit_sub i hi := by
    rw [← map_one f, ← map_pow, ← map_sub]
    exact (z.isUnit_sub i hi).map _

@[simp] lemma ζ_map (f : R →+* S) : (z.map f).ζ = f z.ζ := rfl

@[simp] lemma unit_map (f : R →+* S) :
    (z.map f).unit = Units.map f.toMonoidHom z.unit := Units.ext rfl

@[simp] lemma map_id : z.map (RingHom.id _) = z := rfl

lemma map_comp (f : R →+* S) (g : S →+* T) :
    z.map (g.comp f) = (z.map f).map g := rfl

/-- Identification of the constant cyclic group with roots of unity. -/
def exp (a : ZMod n) : Rˣ := z.unit ^ a.val

lemma exp_val (a : ZMod n) : (z.exp a : R) = z.ζ ^ a.val := rfl

lemma exp_pow (a : ZMod n) : z.exp a ^ n = 1 := by
  rw [exp, pow_right_comm, z.unit_pow, one_pow]

@[simp] lemma exp_natCast (a : ℕ) : z.exp a = z.unit ^ a := by
  rw [exp, ZMod.val_natCast, ← pow_eq_pow_mod a z.unit_pow]

@[simp] lemma exp_zero : z.exp 0 = 1 := by
  simpa using z.exp_natCast 0

@[simp] lemma exp_one : z.exp 1 = z.unit := by
  simpa using z.exp_natCast 1

lemma exp_add (a b : ZMod n) : z.exp (a + b) = z.exp a * z.exp b := by
  have := z.neZero
  rw [exp, ZMod.val_add, ← pow_eq_pow_mod _ z.unit_pow, pow_add]
  rfl

lemma exp_natCast_mul (a : ℕ) (b : ZMod n) :
    z.exp (a * b) = z.exp b ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add, ih, pow_succ]

lemma exp_neg (a : ZMod n) : z.exp (-a) = (z.exp a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← exp_add, neg_add_cancel, exp_zero]

lemma exp_sub (a b : ZMod n) : z.exp (a - b) = z.exp a / z.exp b := by
  rw [sub_eq_add_neg, exp_add, exp_neg, div_eq_mul_inv]

lemma exp_map (f : R →+* S) (a : ZMod n) :
    (z.map f).exp a = Units.map f.toMonoidHom (z.exp a) := by
  rw [exp, exp, unit_map, map_pow]

lemma exp_map_val (f : R →+* S) (a : ZMod n) :
    ((z.map f).exp a : S) = f (z.exp a) := by
  rw [exp_map]
  rfl

lemma isUnit_exp_sub {a : ZMod n} (ha : a ≠ 0) :
    IsUnit ((z.exp a : R) - 1) := by
  have := z.neZero
  refine z.isUnit_sub _ ?_
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

lemma exp_injective [Nontrivial R] : Function.Injective z.exp := by
  intro a b h
  by_contra! h'
  refine (z.isUnit_exp_sub (sub_ne_zero.mpr h')).ne_zero ?_
  rw [exp_sub, h, div_self', Units.val_one, sub_self]

lemma exists_exp_of_isDomain [IsDomain R] (x : R) (hx : x ^ n = 1) :
    ∃ a, (z.exp a : R) = x := by
  have := z.neZero
  obtain ⟨i, -, hi⟩ := z.isPrimitiveRoot.eq_pow_of_pow_eq_one hx
  exact ⟨i, by rw [exp_natCast]; exact hi⟩

/-- Reduce the modulus by powering. -/
def lower (h : m ∣ n) : KummerRoot m R where
  ζ := z.ζ ^ (n / m)
  pos := Nat.pos_of_dvd_of_pos h z.pos
  invertible := by
    rw [isUnit_iff_dvd_one]
    exact (Nat.cast_dvd_cast h).trans (isUnit_iff_dvd_one.mp z.invertible)
  pow_eq_one := by rw [← pow_mul, Nat.div_mul_cancel h, z.pow_eq_one]
  isUnit_sub i hi := by
    rw [← pow_mul]
    refine z.isUnit_sub _ (fun hh => hi ?_)
    have hp := Nat.div_pos (Nat.le_of_dvd z.pos h) (Nat.pos_of_dvd_of_pos h z.pos)
    rw [← Nat.mul_dvd_mul_iff_left hp, Nat.div_mul_cancel h]
    exact hh

lemma ζ_lower (h : m ∣ n) : (z.lower h).ζ = z.ζ ^ (n / m) := rfl

lemma unit_lower (h : m ∣ n) : (z.lower h).unit = z.unit ^ (n / m) := Units.ext rfl

lemma map_lower (f : R →+* S) (h : m ∣ n) :
    (z.lower h).map f = (z.map f).lower h := by
  ext
  rw [ζ_map, ζ_lower, ζ_lower, ζ_map, map_pow]

lemma exp_lower (h : m ∣ n) (a : ZMod n) :
    (z.lower h).exp (ZMod.castHom h (ZMod m) a) = z.exp a ^ (n / m) := by
  have := z.neZero
  rw [← ZMod.natCast_zmod_val a, map_natCast, exp_natCast, exp_natCast,
    unit_lower, pow_right_comm]

/-- Change the chosen primitive root. -/
def twist (u : (ZMod n)ˣ) : KummerRoot n R where
  ζ := z.exp u
  pos := z.pos
  invertible := z.invertible
  pow_eq_one := congrArg Units.val (z.exp_pow u)
  isUnit_sub i hi := by
    have h : (i : ZMod n) * u ≠ 0 := by
      intro he
      have : (i : ZMod n) = 0 := u.isUnit.mul_right_cancel (he.trans (zero_mul _).symm)
      exact hi ((ZMod.natCast_eq_zero_iff ..).mp this)
    simpa only [exp_natCast_mul, Units.val_pow_eq_pow_val] using z.isUnit_exp_sub h

lemma unit_twist (u : (ZMod n)ˣ) : (z.twist u).unit = z.exp u := Units.ext rfl

lemma ζ_twist (u : (ZMod n)ˣ) : (z.twist u).ζ = z.exp u := rfl

lemma exp_twist (u : (ZMod n)ˣ) (a : ZMod n) :
    (z.twist u).exp a = z.exp (a * u) := by
  have := z.neZero
  rw [← ZMod.natCast_zmod_val a, exp_natCast, exp_natCast_mul, unit_twist]

lemma map_twist (f : R →+* S) (u : (ZMod n)ˣ) :
    (z.twist u).map f = (z.map f).twist u :=
  KummerRoot.ext (z.exp_map_val f u).symm

end

open IsLocalRing

lemma eq_of_pow_eq_of_map_eq (f : R →+* S) [IsLocalHom f] {x y : R}
    (hn : IsUnit (n : R)) (hx : IsUnit x) (h : x ^ n = y ^ n)
    (e : f x = f y) : x = y := by
  have hu : IsUnit (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) := by
    rw [← isUnit_map_iff f, RingHom.map_geom_sum₂, ← e, geom_sum₂_self,
      ← map_natCast f]
    exact (hn.map _).mul ((hx.map _).pow _)
  refine sub_eq_zero.mp (hu.mul_left_cancel ?_)
  rw [geom_sum₂_mul, h, sub_self, mul_zero]

section
variable [IsLocalRing R] (z : KummerRoot n R)

lemma exists_exp_val (x : R) (hx : x ^ n = 1) : ∃ a, (z.exp a : R) = x := by
  obtain ⟨a, ha⟩ := (z.map (residue R)).exists_exp_of_isDomain ((residue R) x)
    (by rw [← map_pow, hx, map_one])
  rw [exp_map_val] at ha
  refine ⟨a, eq_of_pow_eq_of_map_eq (residue R) z.invertible (z.exp a).isUnit ?_ ha⟩
  rw [← Units.val_pow_eq_pow_val, exp_pow, hx]
  rfl

lemma exists_exp (x : Rˣ) (hx : x ^ n = 1) : ∃ a, z.exp a = x := by
  obtain ⟨a, ha⟩ := z.exists_exp_val x (congrArg Units.val hx)
  exact ⟨a, Units.ext ha⟩

lemma exists_twist (z' : KummerRoot n R) : ∃ u, z.twist u = z' := by
  have := z.neZero
  obtain ⟨a, ha⟩ := z.exists_exp z'.unit z'.unit_pow
  obtain ⟨b, hb⟩ := z'.exists_exp z.unit z.unit_pow
  have h : a * b = 1 := by
    apply z.exp_injective
    rw [exp_one, ← ZMod.natCast_zmod_val b, mul_comm, exp_natCast_mul, ha]
    exact hb
  exact ⟨⟨a, b, h, (mul_comm _ _).trans h⟩, KummerRoot.ext (congrArg Units.val ha)⟩

end

variable {K : Type*} [Field K]

def ofField {ζ : K} (hz : IsPrimitiveRoot ζ n) (hn : (n : K) ≠ 0) :
    KummerRoot n K where
  ζ := ζ
  pos := Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.cast_zero ..))
  invertible := isUnit_iff_ne_zero.mpr hn
  pow_eq_one := hz.pow_eq_one
  isUnit_sub i hi := by
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    exact fun h => hi (hz.dvd_of_pow_eq_one i h)

lemma nonempty_of_sepClosed [IsSepClosed K] (hn : (n : K) ≠ 0) :
    Nonempty (KummerRoot n K) := by
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact ⟨ofField hz hn⟩

open Polynomial in
lemma lift_root [HenselianLocalRing R] (hn : IsUnit (n : R)) (x : R)
    (y : ResidueField R) (hy : y ^ n = residue R x) (hy0 : y ≠ 0) :
    ∃ z : R, z ^ n = x ∧ residue R z = y := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn.ne_zero (Nat.cast_zero ..)
  obtain ⟨a, rfl⟩ := residue_surjective y
  have ha := (isUnit_map_iff (residue R) a).mp (isUnit_iff_ne_zero.mpr hy0)
  obtain ⟨z, hz, h⟩ := HenselianLocalRing.is_henselian (X ^ n - C x)
    (monic_X_pow_sub_C x hn0) a
    (by rw [← residue_eq_zero_iff, eval_sub, eval_pow, eval_X, eval_C,
      map_sub, map_pow, hy, sub_self])
    (by
      rw [map_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      exact hn.mul (ha.pow _))
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at h
  exact ⟨z, hz, h⟩

section
variable [StrictHenselian R]

lemma pow_surjective (hn : IsUnit (n : R)) (x : Rˣ) : ∃ y : Rˣ, y ^ n = x := by
  have : NeZero (n : ResidueField R) := by
    rw [← map_natCast (residue R)]
    exact ⟨(hn.map _).ne_zero⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hn.ne_zero (Nat.cast_zero ..)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (residue R x) n
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (x.isUnit.map (residue R)).ne_zero (hy.symm.trans (zero_pow hn0))
  obtain ⟨z, hz, rfl⟩ := lift_root hn x y hy hy0
  have hu := (isUnit_map_iff (residue R) z).mp (isUnit_iff_ne_zero.mpr hy0)
  exact ⟨hu.unit, Units.ext hz⟩

lemma nonempty_of_strict (hn : IsUnit (n : R)) :
    Nonempty (KummerRoot n R) := by
  have hn' : (n : ResidueField R) ≠ 0 := by
    rw [← map_natCast (residue R)]
    exact (hn.map _).ne_zero
  obtain ⟨z⟩ := nonempty_of_sepClosed hn'
  obtain ⟨ζ, hζ, e⟩ := lift_root hn 1 z.ζ (by rw [z.pow_eq_one, map_one]) z.isUnit.ne_zero
  refine ⟨⟨ζ, z.pos, hn, hζ, fun i hi => ?_⟩⟩
  rw [← isUnit_map_iff (residue R), map_sub, map_pow, map_one, e]
  exact z.isUnit_sub i hi

lemma exists_of_map [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (z : KummerRoot n S) :
    ∃ z₀ : KummerRoot n R, z₀.map f = z := by
  have hn : IsUnit (n : R) := by
    rw [← isUnit_map_iff f, map_natCast]
    exact z.invertible
  obtain ⟨z₀⟩ := nonempty_of_strict hn
  obtain ⟨u, hu⟩ := (z₀.map f).exists_twist z
  exact ⟨z₀.twist u, (map_twist ..).trans hu⟩

end

end KummerRoot

end OAI.NumberTheory.Transcendence
