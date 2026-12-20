module
public import OAI.NumberTheory.RankCircuits.XL.DL.Spectrum

/-!
# A DL condition forces the spectral point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {K : Type} [Field K]

namespace Strings

variable (S : Strings q) {V : Type} [AddCommGroup V] [Module K V]
    (r : Representation K (G q) V)

def scan (θ : K) : End K V := upSum r * ringSum (r S.D) (n q * m q) θ
def hide (θ : K) : End K V := ringSum (r S.B) (m q) θ

def Test (θ : K) : Prop :=
  ∀ x, (∀ g, S.scan r θ (r g x) = 0) → S.hide r θ x = 0

end Strings

namespace Noble

open LinearMap

variable (N : Noble K q) (S : Strings q)

/-- Projection to D-character a combined (up to scaling) with U-fixed projection. -/
def comb (a : K) : End K N.V := spin (N.r S.D) (n q) a * upSum N.r

theorem comb_eigen {a} (ha : a ∈ circle K (n q)) :
    N.r S.D * N.comb S a = a • N.comb S a := by
  rw [comb, ← mul_assoc,mul_spin (N.D_pow S) ha,smul_mul_assoc]

theorem comb_up (a x) : N.r (upper x) * N.comb S a = N.comb S a := by
  have d : Commute (upSum N.r) (N.r S.D) := (diag_upSum ..).symm
  have e : Commute (upSum N.r) (spin (N.r S.D) (n q) a) :=
    (Commute.sum_right _ _ _ fun i _ => (d.pow_right i).smul_right _).smul_right _
  rw [comb,← e.eq, ← mul_assoc,upper_upSum]

variable [CharZero K]

theorem comb_fix {a} (nz : a ≠ 0) {x : N.V}
    (d : N.r S.D x = a • x) (up : ∀ r, N.r (upper r) x = x) :
    N.comb S a x = (q.val : K) • x := by
  rw [comb,End.mul_apply,upSum,LinearMap.sum_apply]
  simp_rw [up]
  rw [sum_const,card_univ,card_k, ← Nat.cast_smul_eq_nsmul K,map_smul,spin_fix nz d]

theorem comb_sq {a} (ha : a ∈ circle K (n q)) :
    N.comb S a * N.comb S a = (q.val : K) • N.comb S a := by
  ext x
  exact N.comb_fix S (circle_ne ha)
    (DFunLike.congr_fun (N.comb_eigen S ha) x)
    (fun r => DFunLike.congr_fun (N.comb_up S _ r) x)

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem trace_comb {a} (ha : a ∈ circle K (n q)) :
    trace K N.V (N.comb S a) = (q.val : K) * (N.dev S (.inl a) : K) := by
  have each (i : Fin (n q)) :
      trace K N.V ((N.r S.D)^i.val * upSum N.r) =
        q.val * trace K N.V ((N.r S.D)^i.val) +
          if i = 0 then n q * (N.χ (u q) - N.χ 1) else 0 := by
    rw [← map_pow, upSum, mul_sum,map_sum]
    simp_rw [← map_mul N.r]
    exact N.central.D_upper_total S _
  rw [comb,spin,ringSum,smul_mul_assoc,sum_mul,map_smul,smul_eq_mul,map_sum,
    dev, Int.cast_sub,Int.cast_natCast,Int.cast_natCast, freq_formula (N.D_pow S) ha,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [smul_mul_assoc,map_smul, smul_eq_mul,each,mul_add]
  rw [sum_add_distrib]
  simp_rw [mul_left_comm (a⁻¹ ^ _) (q.val : K)]
  rw [← mul_sum]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Fin.val_zero,pow_zero,
    one_mul,N.χ_u S]
  have : (n q : K) ≠ 0 := NeZero.ne _
  field_simp; ring

theorem point_comb {a} (ha : a ∈ circle K (n q)) (h : N.comb S a ≠ 0) :
    N.point S = a + a⁻¹ := by
  refine N.point_at S (x := .inl a) ?_
  have k : (Sum.inl a) ∈ slots K q := inl_mem_disjSum.mpr ha
  refine mem_filter.mpr ⟨k, ((N.rank_one_and_binary S).2 _ k).resolve_left ?_⟩
  intro z
  have nz : (q.val : K) ≠ 0 := NeZero.ne _
  let p := (q.val : K)⁻¹ • N.comb S a
  have idm : p * p = p := by
    unfold p
    rw [smul_mul_assoc,mul_smul_comm,N.comb_sq S ha,inv_smul_smul₀ nz]
  have e : p = 0 := by
    rw [← trace_idem_zero idm]
    simp [p,N.trace_comb S ha,z]
  exact h ((smul_eq_zero.mp e).resolve_left (inv_ne_zero nz))

theorem point_operator :
    (N.r S.D + N.r S.D⁻¹) * upSum N.r = N.point S • upSum N.r := by
  have e : ∑ a ∈ circle K (n q), N.comb S a = upSum N.r := by
    simp only [comb, ← sum_mul,sum_spin,one_mul]
  rw [← e,mul_sum,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases z : N.comb S a = 0
  · rw [z,mul_zero,smul_zero]
  rw [add_mul,N.comb_eigen S ha,N.point_comb S ha z,add_smul,add_right_inj]
  apply smul_right_injective _ (circle_ne ha)
  dsimp only
  rw [smul_inv_smul₀ (circle_ne ha),← mul_smul_comm, ← N.comb_eigen S ha,← mul_assoc,
    ← map_mul,inv_mul_cancel,map_one,one_mul]

/-- Consequence of the DL constraint. -/
theorem test_point {θ} (h : S.Test N.r θ) (rt : θ ^ (n q * m q) = 1) :
    N.point S = θ + θ⁻¹ := by
  have nz : θ ≠ 0 := circle_ne (mem_circle.mpr rt)
  by_cases z : S.scan N.r θ = 0
  · have t : ringSum (N.r S.B) (m q) θ = 0 := by
      ext x
      exact h x (fun _ => by rw [z]; rfl)
    have g := mul_ringSum (N.B_pow S) θ
    rw [t,mul_zero,eq_comm,smul_eq_zero] at g
    have a : θ⁻¹ ∈ circle K (m q) :=
      circle_inv (mem_circle.mpr (sub_eq_zero.mp (g.resolve_right one_ne_zero)).symm)
    have hz : freq (N.r S.B) (m q) θ⁻¹ = 0 := by
      rw [freq,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
      simp [spin,t]
    have lab : Sum.inr θ⁻¹ ∈ N.labels S :=
      mem_filter.mpr ⟨inr_mem_disjSum.mpr a,by simp [dev,N.rank_one S,hz]⟩
    simpa [color,add_comm] using N.point_at S lab
  · let p := ringSum (N.r S.D) (n q * m q) θ
    have pow : (N.r S.D) ^ (n q * m q) = 1 := by rw [pow_mul,N.D_pow,one_pow]
    have d : N.r S.D * p = θ⁻¹ • p := by
      have e := mul_ringSum pow θ
      rw [rt,sub_self,zero_smul,sub_mul,one_mul,smul_mul_assoc,sub_eq_zero] at e
      exact ((inv_smul_eq_iff₀ nz).mpr e).symm
    let u := upSum N.r * p
    have d' : N.r S.D * u = θ⁻¹ • u := by
      have c : Commute (N.r S.D) (upSum N.r) := diag_upSum ..
      unfold u
      rw [← mul_assoc,c.eq,mul_assoc,d,mul_smul_comm]
    have i : N.r S.D⁻¹ * u = θ • u := by
      apply smul_right_injective _ (inv_ne_zero nz)
      dsimp only
      rw [inv_smul_smul₀ nz,← mul_smul_comm,← d',← mul_assoc, ← map_mul,inv_mul_cancel,map_one,
        one_mul]
    have w : (N.r S.D + N.r S.D⁻¹) * u = N.point S • u := by
      unfold u; rw [← mul_assoc,N.point_operator,smul_mul_assoc]
    rw [add_mul,d',i,add_comm,← add_smul] at w
    exact smul_left_injective K (show u ≠ 0 from z) w.symm

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
