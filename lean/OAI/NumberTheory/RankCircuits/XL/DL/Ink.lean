module
public import OAI.NumberTheory.RankCircuits.XL.DL.Spectrum

/-!
# Integral interpolation

All character differences within each determinant fiber are integral
polynomial functions of the spectral point. We work with a fixed
algebraically closed characteristic-zero field K (ultimately ℚp-bar).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


namespace Strings

open Polynomial
variable {q : Primes} (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S : Strings q)

def InkRel (g h : G q) : Prop :=
  ∃ p : ℤ[X], ∀ N : Noble K q, aeval (N.point S) p = N.χ g - N.χ h

omit [CharZero K] [IsAlgClosed K] in
theorem ink_const {g h} (c : ℤ) (e : ∀ N : Noble K q, N.χ g - N.χ h = c) :
    S.InkRel K g h :=
  ⟨C c,fun N => by simp [e]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem ink_eq {g h} (e : ∀ N : Noble K q, N.χ g = N.χ h) : S.InkRel K g h :=
  S.ink_const K 0 (fun N => by rw [e]; simp)


omit [CharZero K] [IsAlgClosed K] in
theorem ink_scale (g s) : S.InkRel K (g * scalar s) g :=
  S.ink_eq K (fun N => N.central.scalar' ..)

section
omit [CharZero K] [IsAlgClosed K]
variable {K S}

theorem InkRel.symm {g h} : S.InkRel K g h → S.InkRel K h g
  | ⟨p,e⟩ => ⟨-p, fun N => by simp [e]⟩

theorem InkRel.trans {g h i} : S.InkRel K g h → S.InkRel K h i → S.InkRel K g i
  | ⟨p,e⟩,⟨r,f⟩ => ⟨p+r,fun N => by simp [e,f]⟩

end

theorem ink_u : S.InkRel K (u q) 1 :=
  S.ink_const K (-q.val) (fun N => by rw [N.χ_u S,N.rank_one S]; push_cast; ring)

theorem ink_tempered {r} [NeZero r] (g : G q) (i : Fin r) :
    S.InkRel K (tempered g i) (g ^ i.val) := by
  unfold tempered; split
  · next e => subst i; simpa using S.ink_u K
  · exact S.ink_eq K (fun _ => rfl)

omit [IsAlgClosed K] in
private theorem cheby (i : ℕ) :
    ∃ p : ℤ[X], ∀ x : K, x ≠ 0 →
      aeval (x + x⁻¹) p = x ^ i + x⁻¹ ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨1+1, by simp⟩
  | one => exact ⟨X, by simp⟩
  | more i h k =>
    obtain ⟨p,h⟩ := h; obtain ⟨r,k⟩ := k
    refine ⟨X*r-p,fun x hx => ?_⟩
    rw [map_sub,map_mul,aeval_X,k x hx,h x hx]
    linear_combination (x ^ i + x⁻¹ ^ i) * mul_inv_cancel₀ hx

theorem ink_pair (i : ℕ) : S.InkRel K (S.D ^ i) (S.B ^ i) := by
  obtain ⟨p,h⟩ := cheby K i
  refine ⟨p + (if n q ∣ i then (n q : ℤ[X]) else 0) -
    (if m q ∣ i then (m q : ℤ[X]) else 0), fun N => ?_⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < #(N.labels S) by rw [N.labels_count]; decide)
  rw [N.difference, N.point_at S hx, map_sub,map_add,h _ (N.color_ne S hx),
    N.moment_at S hx i, apply_ite (aeval _),apply_ite (aeval _)]
  simp

theorem ink_shift (i : ℕ) : S.InkRel K (S.D ^ (i+2)) (S.D ^ i) := by
  rw [show S.D ^ (i+2) = S.D ^ (i+m q) by
    rw [← n_add_two,add_comm (n q),← add_assoc,pow_add _ (i+2),S.D_pow,mul_one]]
  refine (S.ink_pair K _).trans (InkRel.trans ?_ (S.ink_pair K _).symm)
  obtain ⟨s,e⟩ := S.B_pow
  rw [pow_add,e]; exact S.ink_scale K ..

omit [CharZero K] [IsAlgClosed K] in
theorem det_B : ∃ s, det S.B = S.a * s ^ 2 := by
  obtain ⟨i,h⟩ := S.a_bij.2 (det S.B)
  dsimp only at h
  rcases Nat.even_or_odd i.val with ⟨j,e⟩ | ⟨j,e⟩
  · obtain ⟨r,t,f⟩ := S.det_twist S.a
    let x := (S.a ^ j) ^ r * t
    have p : det S.B = (S.a ^ j) ^ 2 := by rw [← h,e,pow_add,pow_two]
    have a : S.a = x ^ 2 := by
      calc
        _ = _ := f
        _ = x ^ 2 := by rw [p]; dsimp [x]; rw [mul_pow,pow_right_comm _ 2 r]
    refine ⟨x⁻¹ * S.a ^ j,?_⟩
    rw [mul_pow,inv_pow,← a,mul_inv_cancel_left,p]
  · exact ⟨S.a ^ j,by rw [← h,e,pow_succ',mul_comm 2 j,pow_mul]⟩

theorem ink_diag (a s : (k q)ˣ) : S.InkRel K (diagA a) (diagA (a * s ^ 2)) := by
  obtain ⟨i,rfl⟩ := S.a_bij.2 a
  obtain ⟨j,rfl⟩ := S.a_bij.2 s
  dsimp only
  rw [← pow_mul,← pow_add,map_pow,map_pow]
  change S.InkRel K (S.D ^ i.val) (S.D ^ _)
  induction j.val with
  | zero => rw [zero_mul,add_zero]; exact S.ink_eq K (fun _ => rfl)
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact ih.trans (S.ink_shift K _).symm

theorem ink_label (x : Tag q) :
    S.InkRel K (companion (S.label x)) (diagA (S.label x).2) := by
  rcases x with ⟨i|i,s⟩
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_D i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    rw [S.det_split,D,← map_pow]
    exact S.ink_diag K _ _
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_B i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    refine (S.ink_pair K _).symm.trans ?_
    obtain ⟨t,h⟩ := S.det_B
    change S.InkRel K _ (diagA (det (S.B ^ i.val * scalar s)))
    rw [map_mul,map_pow,det_scalar,h,mul_pow,pow_right_comm _ 2,
      mul_assoc,← mul_pow,D,← map_pow]
    exact S.ink_diag K _ _

/-- Character variation within a determinant fiber is integral polynomial. -/
theorem ink (g) : S.InkRel K g (diagA (det g)) := by
  by_cases h : Scalar g
  · obtain ⟨s,rfl⟩ := h
    simpa using (S.ink_scale K 1 s).trans (by
      simpa using S.ink_diag K 1 s :
      S.InkRel K 1 (diagA (s ^ 2)))
  · refine (S.ink_eq K fun N => (N.central.conj (companion_conj h)).symm).trans ?_
    change S.InkRel K (companion (key g)) (diagA (key g).2)
    obtain ⟨x,h⟩ := S.has_label (key g)
    rw [← h]; exact S.ink_label K x

/-- Integer-polynomial ink for Whittaker values. -/
def dyes (g : G q) : ℤ[X] :=
  bite (fun x => Classical.choose (S.ink K (x * g)))

theorem dyes_eval (N : Noble K q) (g) :
    aeval (N.point S) (S.dyes K g) = bite (fun x => N.χ (x * g)) := by
  rw [dyes,map_bite,bite,bite]
  refine sum_congr rfl fun t _ => ?_
  rw [Classical.choose_spec (S.ink K _),Classical.choose_spec (S.ink K _)]
  simp only [map_mul,u,det_upper,mul_one]
  abel

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
