module

public import OAI.ArithmeticGeometry.Langlands.Word.RedLin
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-! Encoding words by chunks. Triangular carry for linear maps. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands
open Word

structure Chunks (n : ℕ) where
  b : ℕ
  k : ℕ
  length : n = k * b

namespace Chunks

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

local notation "p" => (resChar K : ℕ)

lemma mul_cancel {s b : ℕ} (h : s + b ≤ n) {u v : Word K n}
    (hu : (p : Word K n) ^ s * u = p ^ s * v) :
    reduce (by omega : b ≤ n) u = reduce (by omega : b ≤ n) v := by
  obtain ⟨x, rfl⟩ := mk_surjective u
  obtain ⟨y, rfl⟩ := mk_surjective v
  have he : Word.mk n ((p : integers K) ^ s * x) = Word.mk n ((p : integers K) ^ s * y) := by
    simp only [map_mul, map_pow, map_natCast, hu]
  rw [mk_eq_iff_dvd, ← mul_sub] at he
  replace he := (pow_dvd_pow _ h).trans he
  rw [pow_add] at he
  have hne : (p : integers K) ≠ 0 := by
    exact_mod_cast (resChar K).property.ne_zero
  rw [reduce_mk, reduce_mk, mk_eq_iff_dvd]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hne)).mp he

variable (c : Chunks n)

lemma bound (j : Fin c.k) : j.val * c.b + c.b ≤ n :=
  calc
    _ = (j.val + 1) * c.b := by rw [Nat.succ_mul]
    _ ≤ c.k * c.b := Nat.mul_le_mul_right _ j.isLt
    _ = n := c.length.symm

lemma le (j : Fin c.k) : c.b ≤ n := (Nat.le_add_left ..).trans (c.bound j)

/-- Encoding using arbitrary lifts. -/
def pack (v : Fin c.k → Word K c.b) : Word K n :=
  ∑ i, (p : Word K n) ^ (i.val * c.b) * Word.mk n (out (v i))

lemma pack_sub (v w : Fin c.k → Word K c.b) (j) (h : ∀ i < j, v i = w i) :
    ∃ u : Word K n, (p : Word K n) ^ (j.val * c.b) * u = c.pack v - c.pack w ∧
      reduce (c.le j) u = v j - w j := by
  let a (i : Fin c.k) := Word.mk n (out (v i)) - Word.mk n (out (w i))
  have ha (i) (hi : i < j) : a i = 0 := sub_eq_zero.mpr (by rw [h i hi])
  refine ⟨∑ i, (p : Word K n) ^ (i.val * c.b - j.val * c.b) * a i, ?_, ?_⟩
  · rw [Finset.mul_sum, pack, pack, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub]
    change _ = _ * a i
    rcases lt_or_ge i j with hi | hi
    · rw [ha i hi, mul_zero, mul_zero, mul_zero]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.mul_le_mul_right _ hi)]
  · rw [map_sum, Finset.sum_eq_single j]
    · simp only [Nat.sub_self, pow_zero, one_mul, a, map_sub, reduce_mk, mk_out]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hi | hi
      · rw [ha i hi, mul_zero, map_zero]
      have hz : (p : Word K c.b) ^ (i.val * c.b - j.val * c.b) = 0 := by
        have hb : (j.val+1)*c.b ≤ i.val*c.b := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at hb
        have ht := pow_dvd_pow (p : Word K c.b)
          (show c.b ≤ i.val*c.b-j.val*c.b by omega)
        rwa [pow_eq_zero, zero_dvd_iff] at ht
      rw [map_mul, map_pow, map_natCast, hz, zero_mul]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ _))

lemma pack_bijective : Function.Bijective (c.pack (K := K)) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro v w h
    ext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      obtain ⟨u, hu, hu'⟩ := c.pack_sub v w j ih
      rw [h, sub_self] at hu
      have := mul_cancel (c.bound j) (hu.trans (mul_zero _).symm)
      rw [hu', map_zero] at this
      exact sub_eq_zero.mp this
  · rw [Fintype.card_fun, Fintype.card_fin, Word.card, Word.card, ← pow_mul]
    congr 1
    rw [mul_comm, ← mul_assoc, ← c.length]

def digits : Word K n ≃ (Fin c.k → Word K c.b) :=
  (Equiv.ofBijective c.pack c.pack_bijective).symm

lemma pack_digits (x : Word K n) : c.pack (c.digits x) = x := c.digits.symm_apply_apply _


variable {ι : Type}

def rows : (ι → Word K n) ≃ (Fin c.k → ι → Word K c.b) :=
  ((Equiv.refl ι).arrowCongr c.digits).trans (Equiv.piComm _)

lemma rows_apply (x : ι → Word K n) (j i) : c.rows x j i = c.digits (x i) j := rfl

lemma rows_sub (x y : ι → Word K n) (j)
    (h : ∀ i < j, c.rows x i = c.rows y i) :
    ∃ u, (p : Word K n) ^ (j.val * c.b) • u = x - y ∧
      reduce (c.le j) ∘ u = c.rows x j - c.rows y j := by
  have hh (i) := c.pack_sub (c.digits (x i)) (c.digits (y i)) j
    (fun a ha ↦ congrFun (h a ha) i)
  simp only [pack_digits] at hh
  choose u hu hu' using hh
  exact ⟨u, funext hu, funext hu'⟩

variable [Fintype ι] {f : Module.End K (ι → K)}

lemma redLin_reduce (hf : ∀ x, ‖f x‖ ≤ ‖x‖) {b} (h : b ≤ n) (u : ι → Word K n) :
    reduce h ∘ redLin n f u = redLin b f (reduce h ∘ u) := by
  obtain ⟨x, hx⟩ := exists_redVec u
  have hxu : RedVec x (reduce h ∘ u) := fun i ↦ (hx i).reduce h
  exact (show RedVec (f x) (reduce h ∘ redLin n f u) from
    fun i ↦ (hx.map hf i).reduce h).unique (hxu.map hf)

/-- Through the first difference, output chunks are governed by the map
reduced to chunk precision (carries from earlier chunks cancel). -/
lemma carry (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (x y : ι → Word K n) (j) (h : ∀ i < j, c.rows x i = c.rows y i) :
    c.rows (redLin n f x) j - c.rows (redLin n f y) j =
      redLin c.b f (c.rows x j) - redLin c.b f (c.rows y j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h' (i) (hi : i < j) : c.rows (redLin n f x) i = c.rows (redLin n f y) i := by
      rw [← sub_eq_zero, ih i hi (fun a ha ↦ h a (ha.trans hi)), h i hi, sub_self]
    obtain ⟨u, hu, hu'⟩ := c.rows_sub _ _ _ h
    obtain ⟨v, hv, hv'⟩ := c.rows_sub _ _ _ h'
    rw [← map_sub, ← hu, map_smul] at hv
    rw [← hv', ← map_sub, ← hu', ← redLin_reduce hf]
    exact funext fun i ↦ mul_cancel (c.bound j) (congrFun hv i)

/-- Thus a reading by chunks (through a prefix and some chosen output coordinates
of the next) sees no difference between full-word action and chunkwise action. -/
lemma carry_iff (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (hf' : Function.Injective (redLin c.b f))
    (x y : ι → Word K n)
    (s : Fin c.k → ι → Prop)
    (hs : ∀ j i, s j i → ∀ j' < j, ∀ i', s j' i') :
    (∀ j i, s j i → c.rows (redLin n f x) j i = c.rows (redLin n f y) j i) ↔
      ∀ j i, s j i →
        redLin c.b f (c.rows x j) i = redLin c.b f (c.rows y j) i := by
  constructor
  · intro h j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro i hi
      have hp (a) (ha : a < j) : c.rows x a = c.rows y a :=
        hf' (funext fun i' ↦ ih a ha i' (hs j i hi a ha i'))
      rw [← sub_eq_zero, ← Pi.sub_apply, ← c.carry hf x y j hp, Pi.sub_apply,
        h j i hi, sub_self]
  · intro h j i hi
    have hp (a) (ha : a < j) : c.rows x a = c.rows y a :=
      hf' (funext fun i' ↦ h a i' (hs j i hi a ha i'))
    rw [← sub_eq_zero, ← Pi.sub_apply, c.carry hf x y j hp, Pi.sub_apply, h j i hi, sub_self]

end Chunks

namespace Chunks

abbrev whole (n : ℕ) : Chunks n := ⟨n, 1, (one_mul _).symm⟩

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {ι : Type}

lemma digits_whole (x : Word K n) (j : Fin 1) : (whole n).digits x j = x := by
  have h := (whole n).pack_digits x
  rw [pack] at h
  change ∑ i : Fin 1, _ = _ at h
  rw [Fintype.sum_unique] at h
  simp only [Fin.default_eq_zero, Fin.val_zero, zero_mul, pow_zero, one_mul] at h
  change Word.mk n (out ((whole n).digits x (0 : Fin 1))) = _ at h
  rw [mk_out] at h
  simpa only [Subsingleton.elim j 0] using h

lemma rows_whole (x : ι → Word K n) (j : Fin 1) : (whole n).rows x j = x :=
  funext fun _ ↦ digits_whole _ _

end Chunks
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
