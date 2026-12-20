module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Extension
public import OAI.NumberTheory.RankCircuits.LT.Outer.Satellite
public import OAI.NumberTheory.RankCircuits.XL.Seed.Couple
import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open Classic

lemma rough_cp {t S a} (ha : Depleted t S a)
    (E : Echo) (u : ℕ →* ℂ)
    (good : ∀ᶠ q : Primes in cofinite, q ∈ S ∧
      ∀ n, E.coeff (q.val * n) =
        (u q * t q) * E.coeff n - (u q ^ 2 * tri q) * pushCoeff q E.coeff n) :
    ∃ B, ∀ n, 0 < n → Rough B n → E.coeff n = u n * a n := by
  obtain ⟨B,h⟩ := large_iff.mp good
  refine ⟨B,fun n hn hr => rough_rec (P := fun n => E.coeff n = u n * a n)
    (by simp [ha.one]) ?_ hn hr⟩
  intro q hq n hn _ eq eq'
  obtain ⟨qs,recE⟩ := h q hq
  rw [recE,eq,map_mul,eq_sub_of_add_eq (ha.good q qs n hn),pushCoeff]
  split
  next d =>
    have e : u n = u q * u (n / q.val) := by rw [← map_mul,Nat.mul_div_cancel' d]
    rw [eq' d,e]
    ring
  ring

lemma Oct.plays_rec (o : Oct) {E : Echo} {m : ℕ} [NeZero m] {ν : DirichletCharacter ℂ m}
    (plays : Plays E o.R ν) :
    ∀ᶠ q : Primes in cofinite, q ≠ trio → ∀ n, E.coeff (q.val * n) =
      (ν q * o.tr (loc q (frob q))) * E.coeff n -
        (ν q ^ 2 * tri q) * pushCoeff q E.coeff n := by
  filter_upwards [plays] with q h ne n
  let g := loc q (frob q)
  obtain ⟨α,β,ha,hb,s,p,tr⟩ := roundPair (o.R g)
    ⟨orderOf (o.ρ g),orderOf_pos _,by rw [← map_pow,o.one_iff,map_pow,pow_orderOf_eq_one]⟩
  have prod : α * β = tri q :=
    p.trans ((o.law.det _).trans ((sign_frob ne).trans (tri_eq _).symm))
  have bd (z : ℂ) (hz : ‖z‖ = 1) : ‖ν q * z‖ ≤ 1 := by
    rw [norm_mul,hz,mul_one]; exact ν.norm_le_one _
  rw [E.pair_rec q (bd _ ha.norm) (bd _ hb.norm) (fun k => by
    rw [h,tr,mul_pow,mul_pow,mul_add]), ← mul_add,s,
    mul_mul_mul_comm (ν q) α, prod, ← sq]
  rfl

lemma Tepee.might (tepee : Tepee) : Might where
  extend {r R} law {m} hm {ν E} nice plays {_ _ _ _} refe s right := by
    have : NeZero m := ⟨hm.ne'⟩
    let o : Oct := ⟨r,R,law⟩
    obtain ⟨t,S,h,⟨M,f,hM,_,_,dep⟩,alt⟩ := tepee o
    obtain ⟨j,matchQ⟩ :
        ∃ j : ℕ, ∀ᶠ q : Primes in cofinite, t q = ω q ^ j * o.tr (loc q (frob q)) :=
      alt.elim (fun a => ⟨0,by simpa⟩) (fun b => ⟨1,by simpa⟩)
    let u : ℕ →* ℂ :=
      { toFun := fun n => ν n * ω n ^ j
        map_one' := by simp
        map_mul' := by intros; simp [mul_pow]; ring }
    obtain ⟨B,agree⟩ := rough_cp dep E u (by
      filter_upwards [h.cofin,matchQ,o.plays_rec plays] with q hq eq recQ
      have ne : q ≠ trio := by rintro rfl; exact h.away hq
      have par : (ω q ^ j)^2 = 1 := by rw [pow_right_comm,← sign_frob ne,sign_sq,one_pow]
      refine ⟨hq,fun n => ?_⟩
      rw [recQ ne,eq,show u q = ν q * ω q ^ j from rfl,mul_pow,par,
        mul_assoc (ν q) (ω q ^ j), ← mul_assoc (ω q ^ j),← sq,par,one_mul,mul_one])

    refine Extension.regular ?_ agree nice refe (by linarith)
    have : NeZero M := ⟨hM.ne'⟩
    convert Embers.color (Embers.color (Embers.initial f) (fun x => ω x ^ j)) ν using 1
    funext n
    rw [← mul_assoc]; rfl

end OAI.NumberTheory.RankCircuits.LT.Outer
