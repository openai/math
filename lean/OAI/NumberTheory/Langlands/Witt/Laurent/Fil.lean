module

public import OAI.NumberTheory.Langlands.TeichmullerDigits
import Mathlib.RingTheory.WittVector.Truncated

/-! # Filtration of the rational Witt ring -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.Langlands.Witt.Laurent

open Langlands

open Langlands.AG

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x y z : Laurent p R} {a b : ℤ}

/-- `p` raised to an integer power. -/
def pz (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (a : ℤ) : Laurent p R :=
  ↑(pu p R ^ a)

@[simp] lemma pz_zero : pz p R 0 = 1 := by simp [pz]
@[simp] lemma pz_one : pz p R 1 = p := by simp [pz]
@[simp] lemma pz_natCast (n : ℕ) : pz p R n = p ^ n := by simp [pz]

lemma pz_add (a b : ℤ) : pz p R (a + b) = pz p R a * pz p R b := by
  simp [pz, zpow_add]

lemma pz_mul_cancel (x : Laurent p R) (a : ℤ) :
    pz p R (-a) * (pz p R a * x) = x := by
  rw [← mul_assoc, ← pz_add]; simp

lemma pz_neg_mul_cancel (x : Laurent p R) (a : ℤ) :
    pz p R a * (pz p R (-a) * x) = x := by
  rw [← mul_assoc, ← pz_add]; simp

lemma isUnit_pz (a : ℤ) : IsUnit (pz p R a) := (pu p R ^ a).isUnit

lemma hom_pz (f : Laurent p R →+* Laurent p S) (a : ℤ) :
    f (pz p R a) = pz p S a := by
  have hp : Units.map f.toMonoidHom (pu p R) = pu p S := Units.ext (map_natCast f p)
  exact congrArg Units.val <| (map_zpow _ _ _).trans (congrArg (· ^ a) hp)

variable [PerfectRing R p] [ZeroCast R p]

lemma digit_pz_mul (x : Laurent p R) (a b : ℤ) :
    (pz p R a * x).digit b = x.digit (b - a) := by
  rw [mul_comm]
  exact x.digit_mul_zpow a b

/-- `x` belongs to filtration step `a`: all digits before `a` vanish. -/
def Fil (x : Laurent p R) (a : ℤ) : Prop := ∀ i < a, x.digit i = 0

lemma Fil.weaken (h : x.Fil b) (hab : a ≤ b) : x.Fil a :=
  fun i hi => h i (hi.trans_le hab)

lemma exists_fil (x : Laurent p R) : ∃ a, x.Fil a := x.eventually_digit_zero

@[simp] lemma zero_fil (a : ℤ) : (0 : Laurent p R).Fil a := fun _ _ => digit_zero _

lemma eq_zero_of_fil (h : ∀ a, x.Fil a) : x = 0 := ext_digit fun i => by
  rw [digit_zero]; exact h _ i (lt_add_one i)

lemma fil_pz_mul :
    (pz p R a * x).Fil b ↔ x.Fil (b - a) := by
  constructor
  · intro h i hi
    simpa [digit_pz_mul] using h (i+a) (by omega)
  · intro h i hi
    rw [digit_pz_mul]
    exact h _ (by omega)

lemma fil_of (w : WittVector p R) : (of w).Fil 0 := fun _ hi => digit_of_neg w hi

lemma fil_zero_iff : x.Fil 0 ↔ ∃ w, of w = x := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := WittVector.exists_digit (p := p) (fun i => x.digit i)
    exact ⟨w, ext_digit fun
      | .ofNat i => (digit_of_nat w i).trans (hw i)
      | .negSucc i => by rw [digit_of_neg w (by omega), h _ (by omega)]⟩
  · rintro ⟨w, rfl⟩
    exact fil_of w

lemma fil_iff : x.Fil a ↔ ∃ w, pz p R a * of w = x := by
  constructor
  · intro h
    have h' : (pz p R (-a) * x).Fil 0 := fil_pz_mul.mpr (by simpa)
    obtain ⟨w, hw⟩ := fil_zero_iff.mp h'
    exact ⟨w, by rw [hw, pz_neg_mul_cancel]⟩
  · rintro ⟨w, rfl⟩
    rw [fil_pz_mul, sub_self]
    exact fil_of w

@[simp] lemma one_fil : (1 : Laurent p R).Fil 0 := fil_zero_iff.mpr ⟨1, map_one _⟩

@[simp] lemma pz_fil (a : ℤ) : (pz p R a).Fil a := fil_iff.mpr ⟨1, by simp⟩

lemma Fil.neg (hx : x.Fil a) : (-x).Fil a := by
  obtain ⟨w, rfl⟩ := fil_iff.mp hx
  exact fil_iff.mpr ⟨-w, by simp⟩

lemma Fil.add (hx : x.Fil a) (hy : y.Fil a) : (x + y).Fil a := by
  obtain ⟨u, rfl⟩ := fil_iff.mp hx
  obtain ⟨v, rfl⟩ := fil_iff.mp hy
  exact fil_iff.mpr ⟨u + v, by rw [map_add, mul_add]⟩

lemma Fil.sub (hx : x.Fil a) (hy : y.Fil a) : (x - y).Fil a := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Fil.trans (hx : (x - y).Fil a) (hy : (y - z).Fil a) : (x - z).Fil a := by
  simpa using hx.add hy

lemma Fil.symm (hx : (x - y).Fil a) : (y - x).Fil a := by
  simpa using hx.neg

lemma Fil.mul (hx : x.Fil a) (hy : y.Fil b) : (x * y).Fil (a+b) := by
  obtain ⟨u, rfl⟩ := fil_iff.mp hx
  obtain ⟨v, rfl⟩ := fil_iff.mp hy
  exact fil_iff.mpr ⟨u * v, by rw [pz_add, map_mul, mul_mul_mul_comm]⟩

@[simp] lemma neg_fil : (-x).Fil a ↔ x.Fil a :=
  ⟨fun h => by simpa using h.neg, Fil.neg⟩

lemma fil_sum {ι : Type*} {s : Finset ι} {f : ι → Laurent p R}
    (h : ∀ i ∈ s, (f i).Fil a) : (∑ i ∈ s, f i).Fil a :=
  Finset.sum_induction f (fun x => Fil x a) (fun _ _ => Fil.add) (zero_fil a) h


lemma fil_of_iff (w : WittVector p R) :
    (of w).Fil a ↔ ∀ i : ℕ, i < a → w.coeff i = 0 := by
  constructor
  · intro h i hi
    rw [← WittVector.digit_pow, ← digit_of_nat, h i hi,
      zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]
  · intro h j hj
    cases j with
    | ofNat i =>
      change (of w).digit (i:ℤ) = 0
      apply (powMulEquiv R (p ^ i)).injective
      rw [map_zero, digit_of_nat, powMulEquiv_apply, WittVector.digit_pow, h i hj]
    | negSucc => exact digit_of_neg w (by omega)

lemma fil_of_sub_iff (u v : WittVector p R) :
    (of u - of v).Fil a ↔ ∀ i : ℕ, i < a → u.coeff i = v.coeff i := by
  have h (x y : WittVector p R) :
      WittVector.truncate a.toNat x = WittVector.truncate a.toNat y ↔
        ∀ i : ℕ, i < a → x.coeff i = y.coeff i :=
    ⟨fun he i hi => congrArg (TruncatedWittVector.coeff ⟨i, by omega⟩) he,
     fun he => TruncatedWittVector.ext fun i => he i (by omega)⟩
  rw [← map_sub, ← h, ← sub_eq_zero, ← map_sub, ← map_zero (WittVector.truncate _), h,
    fil_of_iff]
  simp


lemma fil_sub_iff :
    (x - y).Fil a ↔ ∀ i < a, x.digit i = y.digit i := by
  obtain ⟨b, hb⟩ := x.exists_fil
  obtain ⟨c, hc⟩ := y.exists_fil
  let d := min b c
  obtain ⟨u, rfl⟩ := fil_iff.mp (hb.weaken (show d ≤ b from min_le_left ..))
  obtain ⟨v, rfl⟩ := fil_iff.mp (hc.weaken (show d ≤ c from min_le_right ..))
  rw [← mul_sub, fil_pz_mul, fil_of_sub_iff]
  simp only [digit_pz_mul]
  constructor
  · intro h i hi
    by_cases h' : i - d < 0
    · rw [digit_of_neg _ h', digit_of_neg _ h']
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i - d = j := ⟨(i-d).toNat, by omega⟩
      apply (powMulEquiv R (p ^ j)).injective
      rw [hj, digit_of_nat, digit_of_nat, powMulEquiv_apply, powMulEquiv_apply,
        WittVector.digit_pow, WittVector.digit_pow, h j (by omega)]
  · intro h i hi
    specialize h (i + d) (by omega)
    rw [add_sub_cancel_right, digit_of_nat, digit_of_nat] at h
    rw [← WittVector.digit_pow, ← WittVector.digit_pow, h]


lemma fil_succ_iff :
    x.Fil (a + 1) ↔ x.Fil a ∧ x.digit a = 0 := by
  constructor
  · exact fun h => ⟨h.weaken (by omega), h a (by omega)⟩
  · rintro ⟨h, h'⟩ i hi
    rcases lt_or_eq_of_le (show i ≤ a by omega) with h'' | rfl
    · exact h i h''
    · exact h'

lemma digit_pz_of (a : ℤ) (w : WittVector p R) :
    (pz p R a * of w).digit a = w.coeff 0 := by
  rw [digit_pz_mul, sub_self]
  exact (digit_of_nat w 0).trans w.digit_zero_eq

lemma Fil.digit_add (hx : x.Fil a) (hy : y.Fil a) :
    (x+y).digit a = x.digit a + y.digit a := by
  obtain ⟨u, rfl⟩ := fil_iff.mp hx
  obtain ⟨v, rfl⟩ := fil_iff.mp hy
  rw [← mul_add, ← map_add]
  simp only [digit_pz_of]
  exact map_add WittVector.constantCoeff u v

lemma Fil.digit_sub (hx : x.Fil a) (hy : y.Fil a) :
    (x-y).digit a = x.digit a - y.digit a := by
  rw [eq_sub_iff_add_eq, ← (hx.sub hy).digit_add hy, sub_add_cancel]

lemma Fil.digit_mul (hx : x.Fil a) (hy : y.Fil b) :
    (x*y).digit (a+b) = x.digit a * y.digit b := by
  obtain ⟨u, rfl⟩ := fil_iff.mp hx
  obtain ⟨v, rfl⟩ := fil_iff.mp hy
  rw [mul_mul_mul_comm, ← pz_add, ← map_mul]
  simp only [digit_pz_of]
  exact map_mul WittVector.constantCoeff u v


lemma digit_one (i : ℤ) :
    (1 : Laurent p R).digit i = if i = 0 then 1 else 0 := by
  simpa using (digit_teich (p := p) (1 : R) i)

lemma teich_fil (r : R) : (teich p r).Fil 0 :=
  fil_of _

variable [PerfectRing S p] [ZeroCast S p]

lemma Fil.map (hx : x.Fil a) (f : R →+* S) : (map f x).Fil a := by
  intro i hi
  rw [digit_map, hx i hi, map_zero]

lemma fil_map_iff {f : R →+* S} (hf : Function.Injective f) :
    (map f x).Fil a ↔ x.Fil a :=
  ⟨fun h i hi => hf (by rw [← digit_map, h i hi, map_zero]), fun h => h.map f⟩

@[simp] lemma fil_frob : (frob x).Fil a ↔ x.Fil a :=
  fil_map_iff (pfrobEquiv R p).injective

end OAI.NumberTheory.Langlands.Witt.Laurent
