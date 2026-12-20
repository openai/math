module
public import OAI.NumberTheory.RankCircuits.Place.Basic
public import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Classical

variable {K : Type*} [Field K] {p : Nat.Primes}

def tin (w : FinEmb K p) : Subring K where
  carrier := {x | ‖w x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro x y (hx : ‖w x‖ ≤ 1) (hy : ‖w y‖ ≤ 1)
    change ‖w (x+y)‖ ≤ _
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' := by
    rintro x y (hx : ‖w x‖ ≤ 1) (hy : ‖w y‖ ≤ 1)
    change ‖w (x*y)‖ ≤ _
    rw [map_mul,norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  neg_mem' := by simp

variable (w : FinEmb K p) (e : ℕ)

lemma tin_iff (x) : x ∈ tin w ↔ ‖w x‖ ≤ 1 := Iff.rfl



def tinIdeal (w : FinEmb K p) (e : ℕ) : Ideal (tin w) where
  carrier := {x | ‖w (x : K)‖ ≤ (p.val : ℝ)⁻¹ ^ e}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,ZeroMemClass.coe_zero,map_zero,norm_zero]
    positivity
  add_mem' := by
    intro x y hx hy
    change ‖w ((x : K)+y)‖ ≤ _
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  smul_mem' := by
    intro x y hy
    change ‖w ((x : K)*y)‖ ≤ _
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) x.prop).trans hy

abbrev Tint (w : FinEmb K p) (e : ℕ) := tin w ⧸ tinIdeal w e

def clip (w : FinEmb K p) (e : ℕ) (x : K) : Tint w e :=
  if h : x ∈ tin w then Ideal.Quotient.mk _ ⟨x,h⟩ else 0

lemma clip_val (x : tin w) :
    clip w e (x : K) = Ideal.Quotient.mk _ x := by rw [clip,dite_eq_left x.prop]

lemma clip_zero : clip w e 0 = 0 := (clip_val w e 0).trans (map_zero _)

lemma clip_one : clip w e 1 = 1 := (clip_val w e 1).trans (map_one _)

lemma clip_natCast (n : ℕ) : clip w e n = n :=
  (clip_val w e n).trans (map_natCast _ n)

lemma clip_intCast (n : ℤ) : clip w e n = n :=
  (clip_val w e n).trans (map_intCast _ n)


lemma tint_pow : (p.val : Tint w e)^e = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (tinIdeal w e)), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  change ‖w ((p.val : K)^e)‖ ≤ _
  rw [map_pow,map_natCast,norm_pow,cp_norm_p]

variable {w} {x y : K}

lemma clip_eq (hx : x ∈ tin w) (hy : y ∈ tin w) :
    clip w e x = clip w e y ↔ ‖w (x-y)‖ ≤ (p.val : ℝ)⁻¹ ^ e := by
  rw [clip,clip,dite_eq_left hx,dite_eq_left hy,Ideal.Quotient.eq]
  rfl

lemma clip_add (hx : x ∈ tin w) (hy : y ∈ tin w) :
    clip w e (x+y) = clip w e x + clip w e y := by
  rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (add_mem hx hy),← map_add]
  rfl

lemma clip_sub (hx : x ∈ tin w) (hy : y ∈ tin w) :
    clip w e (x-y) = clip w e x - clip w e y := by
  rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (sub_mem hx hy),← map_sub]
  rfl

lemma clip_mul (hx : x ∈ tin w) (hy : y ∈ tin w) :
    clip w e (x*y) = clip w e x * clip w e y := by
  rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (mul_mem hx hy),← map_mul]
  rfl

lemma clip_sum {ι : Type*} {f : ι → K} (hf : ∀ i, f i ∈ tin w) (s : Finset ι) :
    clip w e (∑ i ∈ s, f i) = ∑ i ∈ s, clip w e (f i) := by

  induction s using Finset.induction with
  | empty => simp [clip_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      clip_add e (hf i) (sum_mem (fun i _ => hf i)),ih]


variable {I J D : Type*}

def TinMat (w : FinEmb K p) (A : Matrix I J K) : Prop :=
  ∀ i j, A i j ∈ tin w

lemma tinMat_iff (A : Matrix I J K) : TinMat w A ↔ ∀ i j, ‖w (A i j)‖ ≤ 1 := Iff.rfl

namespace TinMat
variable {A B : Matrix I J K}

lemma zero : TinMat w (0 : Matrix I J K) := fun _ _ => zero_mem _

lemma one [DecidableEq I] : TinMat w (1 : Matrix I I K) := by
  intro i j; rw [Matrix.one_apply]; split
  · exact one_mem _
  · exact zero_mem _

lemma add (ha : TinMat w A) (hb : TinMat w B) : TinMat w (A+B) :=
  fun _ _ => add_mem (ha ..) (hb ..)

lemma sub (ha : TinMat w A) (hb : TinMat w B) : TinMat w (A-B) :=
  fun _ _ => sub_mem (ha ..) (hb ..)

lemma mul [Fintype J] {C : Matrix J D K} (ha : TinMat w A) (hc : TinMat w C) :
    TinMat w (A*C) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (ha ..) (hc ..)

end TinMat

def clipMat (w : FinEmb K p) (e : ℕ) (A : Matrix I J K) : Matrix I J (Tint w e) :=
  A.map (clip w e)


lemma clipMat_apply (w : FinEmb K p) (e : ℕ) (A : Matrix I J K) (i j) :
    clipMat w e A i j = clip w e (A i j) := rfl

lemma clipMat_zero : clipMat w e (0 : Matrix I J K) = 0 := by ext; exact clip_zero ..

lemma clipMat_one [DecidableEq I] : clipMat w e (1 : Matrix I I K) = 1 := by
  ext; simp [clipMat_apply,Matrix.one_apply]; split <;> simp [clip_zero,clip_one]

variable {A B : Matrix I J K}

lemma clipMat_add (ha : TinMat w A) (hb : TinMat w B) :
    clipMat w e (A+B) = clipMat w e A + clipMat w e B := by
  ext; exact clip_add e (ha ..) (hb ..)

lemma clipMat_sub (ha : TinMat w A) (hb : TinMat w B) :
    clipMat w e (A-B) = clipMat w e A - clipMat w e B := by
  ext; exact clip_sub e (ha ..) (hb ..)

lemma clipMat_mul [Fintype J] {C : Matrix J D K} (ha : TinMat w A) (hc : TinMat w C) :
    clipMat w e (A*C) = clipMat w e A * clipMat w e C := by
  ext
  rw [clipMat_apply, Matrix.mul_apply, Matrix.mul_apply, clip_sum]
  · exact Finset.sum_congr rfl fun _ _ => clip_mul e (ha ..) (hc ..)
  · exact fun _ => mul_mem (ha ..) (hc ..)

lemma clipMat_eq (ha : TinMat w A) (hb : TinMat w B) :
    clipMat w e A = clipMat w e B ↔ ∀ i j, ‖w (A i j - B i j)‖ ≤ (p.val : ℝ)⁻¹ ^ e := by
  exact Matrix.ext_iff.symm.trans (forall₂_congr fun i j => clip_eq e (ha i j) (hb i j))

end OAI.NumberTheory.RankCircuits.Pas
