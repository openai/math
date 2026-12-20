module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Oct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

structure Spell (t : GQ → ℂ) : Prop where
  one : t 1 = 2
  product (x y : GQ) : t x * t y = t (x*y) + sign y * t (x*y⁻¹)

namespace Spell

variable {t : GQ → ℂ} (h : Spell t)
include h

lemma back (x) : t x = sign x * t x⁻¹ := by
  have e := h.product 1 x
  rw [one_mul,one_mul,h.one] at e
  linear_combination e

lemma comm (x y) : t (x*y) = t (y*x) := by
  have e := h.back (x*y⁻¹)
  rw [map_mul,sign_inv,mul_inv_rev,inv_inv] at e
  linear_combination h.product y x - h.product x y - sign y * e -
    sign x * t (y*x⁻¹) * (sign_sq y)

lemma conj (x y) : t (x*y*x⁻¹) = t y := by rw [h.comm, inv_mul_cancel_left]

lemma square (x) : t x ^ 2 = t (x^2) + 2 * sign x := by
  rw [pow_two,h.product,mul_inv_cancel,h.one,mul_comm (sign x),pow_two]

lemma twist : Spell (fun x => sign x * t x) where
  one := by simp [h.one]
  product x y := by
    rw [map_mul,map_mul,sign_inv]
    linear_combination sign x * sign y * h.product x y

end Spell

namespace Oct

variable (o : Oct) {g h : GQ}

def tr (g) := (o.R g).trace

lemma spell : Spell o.tr where
  one := by simp [tr]
  product x y := by
    simp only [tr,map_mul,sign_eq]
    rw [← o.law.det]
    exact skein _ _ _ (by rw [← map_mul,mul_inv_cancel,map_one])

lemma one_iff (g) : o.R g = 1 ↔ o.ρ g = 1 :=
  by rw [o.law.ker,Units.ext_iff]; rfl

lemma tr_eq (e : o.ρ g = o.ρ h) : o.tr g = o.tr h := by
  have k : o.R (g*h⁻¹) = 1 := (o.one_iff _).mpr (by rw [map_mul,e,map_inv,mul_inv_cancel])
  have : o.R g = o.R h := by
    calc o.R g
        _ = o.R (g*h⁻¹) * o.R h := by rw [← map_mul,inv_mul_cancel_right]
        _ = _ := by rw [k, one_mul]
  rw [tr,tr,this]

lemma tr_scalar_one (e : o.ρ g = 1) : o.tr g = 2 :=
  (o.tr_eq (e.trans (map_one o.ρ).symm)).trans o.spell.one

lemma tr_scalar_neg (e : o.ρ g = -1) : o.tr g = -2 := by
  have d := sign_in (o.quats_inside (o.scalar_mem (Or.inr e)))
  have j : o.ρ (g^2) = 1 := by rw [map_pow,e]; simp
  have s := o.spell.square g
  rw [o.tr_scalar_one j,d] at s
  have q : o.tr g ^ 2 = 2 ^ 2 := by rw [s]; norm_num
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp q).resolve_left fun t => ?_
  have k := (o.one_iff _).mpr j
  rw [map_pow,ch,o.law.det, ←sign_eq,d,one_smul, ←tr, t, sub_eq_iff_eq_add] at k
  rw [← two_smul ℂ] at k
  have eq := (o.one_iff g).mp (smul_right_injective _ (two_ne_zero' ℂ) k)
  exact neg_cube_ne _ (e.symm.trans eq)

lemma tr_quarter (q : Quarter (o.ρ g)) : o.tr g = 0 := by
  have s := o.spell.square g
  have e : o.ρ (g^2) = -1 := by rw [map_pow,pow_two,q.mul_self]
  rw [o.tr_scalar_neg e, sign_in (o.quats_inside (o.quarter_mem q))] at s
  simpa using s

lemma tr_out_sq (hg : g ∉ inside) (q : Quarter (o.ρ (g^2))) :
    o.tr g ^ 2 = -2 := by rw [o.spell.square,sign_out hg,o.tr_quarter q]; norm_num

private lemma twins (hg : g ∉ inside) (hh : h ∉ inside) :
    ∃ z, let h' := z*h*z⁻¹; g*h' ∈ o.quats ∧ g*h'⁻¹ ∈ o.quats := by
  let x := g*h⁻¹
  have hx : x ∈ inside := inside_pair hg (mt inside.inv_mem_iff.mp hh)
  refine ⟨x⁻¹, ?_⟩
  rw [inv_inv]; let y := x⁻¹ * h * x
  change g*y ∈ o.quats ∧ g*y⁻¹ ∈ o.quats
  have a := o.square_out hh
  have b := o.square_out (g := h*x⁻¹)
    (mt (inside.mul_mem_cancel_right (inside.inv_mem hx)).mp hh)
  let conj {q} (hq : q ∈ o.quats) (u) :=
    Subgroup.Normal.conj_mem (H := o.quats) inferInstance q hq u
  have sy : y^2 ∈ o.quats := by
    simpa [y,pow_two,mul_assoc] using conj a x⁻¹

  have gy : g*y ∈ o.quats := by
    have : g = x*h := (inv_mul_cancel_right ..).symm
    rw [this]
    simpa [y, pow_succ,mul_assoc] using o.quats.mul_mem (conj b x) (o.cube_in hx)
  exact ⟨gy, by simpa [pow_two,mul_assoc] using o.quats.mul_mem gy (o.quats.inv_mem sy)⟩

private lemma unique {t : GQ → ℂ} (ht : Spell t)
    (agr : ∀ g ∈ o.quats, t g = o.tr g)
    {u : GQ} (hu : u ∉ inside) (qu : Quarter (o.ρ (u^2))) (au : t u = o.tr u) :
    ∀ g, t g = o.tr g := by
  have nz : o.tr u ≠ 0 := fun e => by
    have := o.tr_out_sq hu qu
    rw [e] at this; norm_num at this
  have out {x} (hx : x ∉ inside) : t x = o.tr x := by
    obtain ⟨z,hz,hz'⟩ := o.twins hx hu
    have p := ht.product x (z*u*z⁻¹)
    rw [agr _ hz, agr _ hz', ← o.spell.product, o.spell.conj, ht.conj, au] at p
    exact mul_right_cancel₀ nz p
  let d x := t x - o.tr x
  have same {x} (hx : x ∈ inside) : d (x*u^2) = d x := by
    have p := ht.product (x*u) u
    rw [out (mt (inside.mul_mem_cancel_left hx).mp hu), au, o.spell.product,
      mul_inv_cancel_right, mul_assoc, ←pow_two, sign_out hu] at p
    dsimp [d]; linear_combination -p

  intro x
  by_cases hx : x ∈ inside; swap
  · exact out hx
  have s := same hx
  have i := same (inside.mul_mem hx (inside.inv_mem (inside_square u)))
  rw [inv_mul_cancel_right] at i
  have p := ht.product x (u^2)
  rw [agr _ (o.quarter_mem qu)] at p
  have q := o.spell.product x (u^2)
  rw [o.tr_quarter qu,sign_in (inside_square u)] at p q
  dsimp [d] at s i
  linear_combination (-p+q-s+i)/2

theorem rigid {t : GQ → ℂ} (ht : Spell t)
    (agr : ∀ g ∈ o.quats, t g = o.tr g) :
    (∀ g, t g = o.tr g) ∨ (∀ g, t g = sign g * o.tr g) := by
  obtain ⟨u,hu,qu⟩ := o.outside_exists
  have s := ht.square u
  rw [agr _ (o.quarter_mem qu), ← o.spell.square] at s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with e|e
  · exact Or.inl (o.unique ht agr hu qu e)
  have k : ∀ g, sign g * t g = o.tr g := by
    refine o.unique ht.twist ?_ hu qu ?_
    · intro g hg; rw [agr _ hg,sign_in (o.quats_inside hg),one_mul]
    · rw [e,sign_out hu,neg_mul_neg,one_mul]
  right; intro g
  rw [← k,← mul_assoc, ← pow_two,sign_sq,one_mul]

end Oct
end OAI.NumberTheory.RankCircuits.LT.Outer
