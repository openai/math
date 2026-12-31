module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Neutral
import Mathlib.Analysis.Normed.Ring.Units

/-! # Coarse units -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter

variable {ι : Type} {R : ι → Type} [∀ i, NormedCommRing (R i)]
variable {l : Filter ι}
variable [∀ i, IsUltrametricDist (R i)] [∀ i, NormOneClass (R i)]

variable {x y : ∀ i, R i}

omit [∀ i, IsUltrametricDist (R i)] [∀ i, NormOneClass (R i)] in
lemma Slight.congr (h : Slight l x) (e : ∀ᶠ i in l, x i = y i) : Slight l y :=
  h.mono (e.mono fun _ hi => (congrArg norm hi).ge)

lemma Slight.pow_sub (hy : Mild l y) (h : Slight l (x-y)) (n : ℕ) :
    Slight l (x^n-y^n) := by
  induction n with
  | zero => exact .of_zero (.of_forall fun _ => by simp)
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + (x-y)*y^n by ring]
    exact (ih.mul (hy.of_sub h.mild)).add (h.mul (hy.pow _))

omit [∀ i, NormOneClass (R i)] in
lemma Slight.absorb (hy : Slight l (y-1)) (h : Slight l (x*y)) : Slight l x := by
  apply h.mono
  filter_upwards [hy.lt_one] with i hi
  by_contra! gt
  apply lt_irrefl ‖x i‖
  conv_lhs => rw [show x i = x i * y i + -(x i * (y i - 1)) by ring]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt gt ?_)
  rw [norm_neg]
  exact (norm_mul_le ..).trans_lt (mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt gt) hi)

lemma Slight.cancel_pow (hy : Mild l y) (h : Slight l (x-y))
    (inv : ∃ z, Mild l z ∧ y*z=1)
    {a b : ∀ i, R i} (hb : Mild l b) (n : ℕ) (e : Slight l (a*x^n-b*y^n)) :
    Slight l (a-b) := by
  obtain ⟨z,hz,eq⟩ := inv
  apply Slight.absorb (y := x^n * z^n)
  · simpa only [sub_mul,←mul_pow,eq,one_pow] using (h.pow_sub hy n).mul (hz.pow n)
  rw [←mul_assoc]
  refine Slight.mul ?_ (hz.pow _)
  rw [show (a-b)*x^n = a*x^n-b*y^n - (x^n-y^n)*b by ring]
  exact e.sub ((h.pow_sub hy n).mul hb)

omit [∀ i, IsUltrametricDist (R i)] [∀ i, NormOneClass (R i)] in
lemma Slight.isUnit [∀ i, CompleteSpace (R i)] (h : Slight l (x-y))
    (inv : ∃ z, Mild l z ∧ y*z=1) :
    ∀ᶠ i in l, IsUnit (x i) := by
  obtain ⟨z,hz,e⟩ := inv
  filter_upwards [(h.mul hz).neg.lt_one] with i hi
  have k := (Units.oneSub _ hi).isUnit
  change IsUnit (1 - -((x i - y i) * z i)) at k
  rw [sub_neg_eq_add,sub_mul, show y i * z i = 1 from congrFun e i,
    add_sub_cancel] at k
  exact isUnit_of_mul_isUnit_left k

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
