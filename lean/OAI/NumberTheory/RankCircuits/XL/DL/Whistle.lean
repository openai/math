module
public import OAI.NumberTheory.RankCircuits.XL.DL.Cells
public import Mathlib.RepresentationTheory.Basic

/-!
# A Whittaker operator and detection over rings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

/-- Whittaker stencil applied to a function; unnormalized. -/
def bite {A : Type*} [AddCommGroup A] (f : G q → A) : A :=
  ∑ t : (k q)ˣ, (f (diagA t) - f (diagA t * u q))

theorem map_bite {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {F : Type*} [FunLike F A C] [AddMonoidHomClass F A C]
    (L : F) (f : G q → A) :
    L (bite f) = bite (fun g => L (f g)) := by simp [bite]

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

def whistle (r : Representation R (G q) V) : End R V := bite (fun g => r g)

def upSum (r : Representation R (G q) V) : End R V :=
  ∑ x : k q, r (upper x)

variable (r : Representation R (G q) V)

theorem whistle_apply (x : V) : whistle r x = bite (fun g => r g x) := by
  simp [whistle,bite,LinearMap.sum_apply]


theorem upper_upSum (x) : r (upper x) * upSum r = upSum r := by
  simp_rw [upSum, mul_sum, ← map_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun z => r (upper z))

theorem upSum_upper (x) : upSum r * r (upper x) = upSum r := by
  simp_rw [upSum, sum_mul, ← map_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addRight x) (fun z => r (upper z))

theorem diag_upSum (t) : Commute (r (diagA t)) (upSum r) := by
  simp_rw [Commute,SemiconjBy,upSum,mul_sum, sum_mul, ← map_mul, diag_upper]
  exact Equiv.sum_comp (t.mulLeft) (fun x => r (upper x * diagA t))

theorem whistle_expand :
    whistle r = ∑ t : (k q)ˣ, (r (diagA t) - r (upper t) * r (diagA t)) := by
  simp_rw [whistle,bite,u,diag_upper,mul_one,map_mul]

theorem diag_whistle (t) : r (diagA t) * whistle r = whistle r := by
  simp_rw [whistle,bite,mul_sum,mul_sub, ← map_mul, ← mul_assoc, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft t) (fun x => r (diagA x) - r (diagA x * u q))

theorem upSum_whistle : upSum r * whistle r = 0 := by
  simp [whistle_expand,mul_sum,mul_sub, ← mul_assoc,upSum_upper]

private theorem sum_units {A : Type*} [AddCommMonoid A] (f : k q → A) (h : f 0 = 0) :
    ∑ t : (k q)ˣ, f t = ∑ t, f t := by
  calc
    _ = ∑ t ∈ univ.image (Units.val : (k q)ˣ → k q), f t :=
      (sum_image (fun _ _ _ _ e => Units.ext e)).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro x _ z
      by_cases k : x = 0
      · rw [k,h]
      · exact False.elim (z (mem_image.mpr ⟨Units.mk0 x k,mem_univ _,rfl⟩))

theorem whistle_sq : whistle r * whistle r = (q.val : R) • whistle r := by
  nth_rw 1 [whistle_expand]
  simp_rw [sum_mul, sub_mul,mul_assoc,diag_whistle]
  rw [sum_units (fun x => whistle r - r (upper x) * whistle r) (by simp),sum_sub_distrib,
    sum_const, ← sum_mul, ← upSum, upSum_whistle, sub_zero, card_univ, card_k,
    Nat.cast_smul_eq_nsmul]

theorem whistle_detect :
    ∑ x : k q, r (upper (-x)) * (whistle r * r (upper x)) =
    (q.val : R) • (1 - r (u q)) := by
  rw [whistle_expand]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  have e (t : (k q)ˣ) (x : k q) :
      r (upper (-x)) * ((r (diagA t) - r (upper t) * r (diagA t)) * r (upper x)) =
      (1 - r (upper t)) * (r (upper ((t-1)*x)) * r (diagA t)) := by
    simp_rw [sub_mul,mul_sub,one_mul]
    simp_rw [← map_mul,mul_assoc,diag_upper]
    simp only [← mul_assoc,← upper_add]; ring_nf
  simp_rw [e,← mul_sum,← sum_mul]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp only [Units.val_one, sub_self,zero_mul,upper_zero,map_one,sum_const,card_univ,card_k]
    rw [mul_one,← Nat.cast_smul_eq_nsmul R,mul_smul_comm,mul_one]
  · intro t _ ne
    have g : (t : k q) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ne (Units.ext h))
    have k : (∑ x : k q, r (upper ((t-1)*x))) = upSum r :=
      Equiv.sum_comp (Units.mk0 _ g).mulLeft (fun x => r (upper x))
    rw [k,← mul_assoc,sub_mul,one_mul,upper_upSum,sub_self,zero_mul]

def Flat (r : Representation R (G q) V) (x : V) : Prop :=
  ∀ g, det g = 1 → r g x = x

theorem Flat.act {r : Representation R (G q) V} {x} (h : Flat r x) (k) :
    Flat r (r k x) := by
  intro g e
  have u : det (k⁻¹ * (g * k)) = 1 := by simp [e]
  nth_rw 2 [← h _ u]
  rw [← End.mul_apply,← map_mul,← End.mul_apply,← map_mul,mul_inv_cancel_left]

theorem flat_if (x) (up : ∀ s, r (upper s) x = x) (lo : ∀ s, r (lower s) x = x) :
    Flat r x := by
  have good (g : G q) (d : det g = 1) (nz : g.c ≠ 0) : r g x = x := by
    have factor : g = upper ((g.a - 1) / g.c) * lower g.c * upper ((g.d - 1)/g.c) := by
      have e : g.a * g.d - g.b * g.c = 1 := congrArg Units.val d
      ext <;> simp <;> field_simp
      · ring
      · linear_combination -e
      · ring
    rw [factor]
    simp [up,lo]
  intro g d
  by_cases z : g.c = 0
  · have e := good (g * lower 1) (by simp [d]) (by simpa [z] using (upper_diag z).2)
    rwa [map_mul,End.mul_apply,lo] at e
  · exact good g d z

theorem flat_normal (x)
    (h : ∀ g, r (u q) (r g x) = r g x) : Flat r x := by
  have fixed (s) (g) : r (upper s) (r g x) = r g x := by
    obtain ⟨i,e⟩ := u_power s
    rw [← e,map_pow]
    clear e
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,End.mul_apply,h,ih]
  refine flat_if r x (fun s => by simpa using fixed s 1) ?_
  intro s
  have w : lower s = turn⁻¹ * (upper (-s) * turn) := by
    rw [eq_inv_mul_iff_mul_eq]; ext <;> simp
  rw [w,map_mul,map_mul,End.mul_apply,End.mul_apply,fixed,
    ← End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

theorem flat_of_silent (hq : IsUnit (q.val : R)) {x}
    (h : ∀ g, whistle r (r g x) = 0) : Flat r x := by
  refine flat_normal r x fun g => ?_
  have k := DFunLike.congr_fun (whistle_detect r).symm (r g x)
  rw [LinearMap.smul_apply, LinearMap.sum_apply,sum_eq_zero] at k
  · exact (sub_eq_zero.mp ((hq.smul_eq_zero).mp k)).symm
  · intro t _
    rw [End.mul_apply,End.mul_apply,← End.mul_apply (r (upper t)),← map_mul,h,map_zero]

end OAI.NumberTheory.RankCircuits.XL.DL
