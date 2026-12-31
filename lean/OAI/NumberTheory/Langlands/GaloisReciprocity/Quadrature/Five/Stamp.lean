module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic

/-!
# Quadrature optimality: a valuation argument

Use the prime 2+i. Rather than valuation machinery, keep the
residue on an integral element. `raw` on ℤ[i], `Stamped` after
division by something with residue 1.

For a Laurent sum at u=(2+i)/(2−i), nonvanishing if one unique
term has lowest exponent (assuming unit coefficients).
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

namespace Five
open Complex

def raw (z : ℂ) (r : ZMod 5) : Prop :=
  ∃ a b : ℤ, z = a + b * I ∧ r = a - 2 * b

variable {z w : ℂ} {r s : ZMod 5}

theorem raw.int (a : ℤ) : raw a a := ⟨a,0,by simp⟩

theorem raw.add (hz : raw z r) (hw : raw w s) : raw (z+w) (r+s) := by
  obtain ⟨a,b,rfl,rfl⟩ := hz
  obtain ⟨c,d,rfl,rfl⟩ := hw
  refine ⟨a+c,b+d,?_,?_⟩ <;> push_cast <;> ring

theorem raw.mul (hz : raw z r) (hw : raw w s) : raw (z*w) (r*s) := by
  obtain ⟨a,b,rfl,rfl⟩ := hz
  obtain ⟨c,d,rfl,rfl⟩ := hw
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩ <;> push_cast
  · linear_combination b * d * I_sq
  · have h : (5 : ZMod 5) = 0 := by decide
    linear_combination b * d * h

def Stamped (z : ℂ) (r : ZMod 5) : Prop :=
  ∃ d : ℂ, raw d 1 ∧ raw (d*z) r

theorem Stamped.int (a : ℤ) : Stamped a a :=
  ⟨1,by simpa using raw.int 1,by rw [one_mul]; exact raw.int a⟩

theorem Stamped.add (hz : Stamped z r) (hw : Stamped w s) :
    Stamped (z+w) (r+s) := by
  obtain ⟨a,ha,hz⟩ := hz
  obtain ⟨b,hb,hw⟩ := hw
  refine ⟨a*b,by simpa using ha.mul hb,?_⟩
  rw [show a*b*(z+w) = b*(a*z) + a*(b*w) by ring]
  simpa using (hb.mul hz).add (ha.mul hw)

theorem Stamped.mul (hz : Stamped z r) (hw : Stamped w s) :
    Stamped (z*w) (r*s) := by
  obtain ⟨a,ha,hz⟩ := hz
  obtain ⟨b,hb,hw⟩ := hw
  exact ⟨a*b, by simpa using ha.mul hb, by rw [mul_mul_mul_comm]; exact hz.mul hw⟩

theorem Stamped.nonzero (hz : Stamped z r) (hr : r ≠ 0) : z ≠ 0 := by
  rintro rfl
  obtain ⟨_,_,a,b,e,rfl⟩ := hz
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp at re im
  have ha : a = 0 := by exact_mod_cast re.symm
  have hb : b = 0 := by exact_mod_cast im.symm
  exact hr (by simp [ha,hb])

theorem Stamped.sum {J : Type} {z : J → ℂ} {r : J → ZMod 5}
    (h : ∀ j, Stamped (z j) (r j)) (s : Finset J) :
    Stamped (∑ j ∈ s, z j) (∑ j ∈ s, r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Stamped.int 0
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

def u : Circle := ⟨(3+4*I)/5, by
  change dist ((3+4*I)/5) 0 = 1
  rw [dist_zero_right,norm_div]
  norm_num [Complex.norm_def,Complex.normSq_apply]
  rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num⟩

theorem prime : Stamped (u:ℂ) 0 := by
  refine ⟨-2+I, ⟨-2,1,by simp,by decide⟩, -2,-1,?_,by decide⟩
  change (-2+I)*((3+4*I)/5) = _
  push_cast
  linear_combination 4 / 5 * I_sq

theorem upow (d : ℤ) (hd : 0 < d) : Stamped ((u:ℂ) ^ d) 0 := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  rw [zpow_natCast]
  cases n with
  | zero => simp at hd
  | succ n =>
    clear hd
    induction n with
    | zero => simpa using prime
    | succ n ih => rw [pow_succ]; simpa using ih.mul prime


theorem unique_low {J : Type} [Fintype J] (e c : J → ℤ) (j)
    (low : ∀ i, i ≠ j → e j < e i) (hc : c j = 1 ∨ c j = -1) :
    ∑ i, (c i : ℂ) * (u:ℂ) ^ e i ≠ 0 := by
  classical
  let r i : ZMod 5 := if i = j then c j else 0
  have hr : ∑ i, r i ≠ 0 := by
    simp [r]
    rcases hc with h | h <;> rw [h] <;> decide
  have term (i) : Stamped ((c i : ℂ) * (u:ℂ) ^ (e i - e j)) (r i) := by
    unfold r
    split
    · subst i; simpa using Stamped.int (c j)
    · rename_i ne
      simpa using (Stamped.int (c i)).mul (upow _ (sub_pos.mpr (low i ne)))
  have h := (Stamped.sum term _).nonzero hr
  simp only [sub_eq_add_neg,zpow_add₀ u.coe_ne_zero,← mul_assoc,← Finset.sum_mul] at h
  exact left_ne_zero_of_mul h

theorem distinct : Injective (fun n : ℤ => u ^ n) := by
  suffices sep : ∀ i j : ℤ, i < j → u ^ i ≠ u ^ j by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (sep _ _ h e).elim
    · exact h
    · exact (sep _ _ h e.symm).elim
  intro i j h e
  have eq : (u:ℂ) ^ (j-i) = 1 := by
    rw [← Circle.coe_zpow,zpow_sub,e]
    simp
  have ne := (upow _ (sub_pos.mpr h)).add (Stamped.int (-1))
  rw [eq] at ne
  exact ne.nonzero (by decide) (by simp)

def IntegralPair (z : ℂ) : Prop := ∃ r, raw z r

theorem pair5 : IntegralPair 5 := ⟨_,by simpa using raw.int 5⟩

theorem IntegralPair.mul (hz : IntegralPair z) (hw : IntegralPair w) :
    IntegralPair (z*w) := by
  obtain ⟨_,ha⟩ := hz
  obtain ⟨_,hb⟩ := hw
  exact ⟨_,ha.mul hb⟩

theorem IntegralPair.pow (hz : IntegralPair z) (n : ℕ) : IntegralPair (z ^ n) := by
  induction n with
  | zero => exact ⟨1,by simpa using raw.int 1⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem pair_pow (n H : ℕ) (h : n ≤ H) :
    IntegralPair (5 ^ H * (u:ℂ)^n) := by
  have hz : IntegralPair (5 * (u:ℂ)) := by
    refine ⟨_,3,4,?_,rfl⟩
    change 5*((3+4*I)/5) = _
    push_cast
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,pow_add,mul_assoc, ← mul_pow]
  exact (pair5.pow k).mul (hz.pow n)

/-- Explicit Weil-number normalization: a monic quadratic over
the integers, all of whose roots have the prescribed modulus. -/
def WeilAt (H : ℕ) (z : Circle) : Prop :=
  ∃ p q : ℤ,
    let t := 5 ^ H * (z:ℂ)
    t^2 + p * t + q = 0 ∧ ∀ y : ℂ, y^2 + p * y + q = 0 → ‖y‖ = 5 ^ H

theorem weil_pow (n H : ℕ) (h : n ≤ H) : WeilAt H (u ^ n) := by
  let t := 5 ^ H * ((u ^ n:Circle):ℂ)
  have norm : ‖t‖ = 5^H := by simp [t]
  obtain ⟨_,a,b,e,_⟩ := (show IntegralPair t from pair_pow n H h)
  let p := -2*a
  let q := a^2+b^2
  have fac (y : ℂ) : y^2 + p*y + q = (y-t)*(y-conj t) := by
    rw [e,map_add,map_mul,map_intCast,map_intCast,conj_I]
    dsimp [p,q]
    push_cast
    linear_combination b^2 * I_sq

  refine ⟨p,q,?_,fun y hy => ?_⟩
  · change t^2+_+_ = _
    rw [fac,sub_self,zero_mul]
  rw [fac,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hy
  rcases hy with rfl|rfl
  · exact norm
  · simpa using norm

end Five

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
