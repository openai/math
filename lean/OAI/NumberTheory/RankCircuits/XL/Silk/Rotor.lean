module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Factor
public import OAI.NumberTheory.RankCircuits.XL.Silk.Air
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Cyclic covers over a factorial base -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {B G : Span F} {x y ζ : F} {r n : ℕ} {σ : F ≃+* F}
open Finset


structure Rotor (B G : Span F) (y ζ : F) (r : ℕ) (σ : F ≃+* F) : Prop where
  base : Factored B
  generate : G = adj B y
  ne : y ≠ 0
  branch : y ^ r ∈ B
  radical : ∀ a ∈ B, a ^ r ∈ ⌜y ^ r⌝ * B → a ∈ ⌜y ^ r⌝ * B
  pos : 0 < r
  tame : UnitAt B (r : F)
  root : ζ ∈ B
  prim : IsPrimitiveRoot ζ r
  fixes : ∀ a ∈ B, σ a = a
  turn : σ y = ζ * y
  order : σ ^ r = 1

namespace Rotor
variable (c : Rotor B G y ζ r σ)
include c

lemma box : Box G := c.generate ▸ c.base.box.box_adj y
lemma le : B ≤ G := c.generate ▸ le_adj _ _
lemma y_mem : y ∈ G := c.generate ▸ c.base.box.mem_adj _
lemma fixes_root : σ ζ = ζ := c.fixes _ c.root

omit c in
lemma next (σ : F ≃+* F) (x : F) (i : ℕ) : σ ((σ ^ i) x) = (σ ^ (i+1)) x := by
  rw [pow_succ']; rfl

omit c in
lemma iterate_fixed (e : σ x = x) (i : ℕ) : (σ ^ i) x = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [←Rotor.next,ih,e]

lemma cycle_y (i : ℕ) : (σ ^ i) y = ζ ^ i * y := by
  induction i with
  | zero => simp
  | succ i ih => rw [←Rotor.next,ih,map_mul,map_pow,c.fixes_root,c.turn,←mul_assoc,pow_succ]

lemma cycle (hx : x ∈ G) (i : ℕ) : (σ ^ i) x ∈ G := by
  rw [c.generate] at hx
  refine adj_induction (p := fun x => (σ ^ i) x ∈ G) (by simp)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) (fun a ha n => ?_) hx
  rw [map_mul,map_pow,c.cycle_y,iterate_fixed (c.fixes _ ha)]
  silk [c.le,c.box,c.root,c.y_mem]

lemma pow_cycle (i : ℕ) : (ζ ^ i) ^ r = 1 := by
  rw [pow_right_comm,c.prim.pow_eq_one, one_pow]

lemma phase {i : ℕ} (nd : ¬ r ∣ i) :
    ∑ j ∈ range r, (ζ ^ i) ^ j = 0 := by
  have h := geom_sum_mul (ζ ^ i) r
  rw [c.pow_cycle, sub_self, mul_eq_zero, sub_eq_zero] at h
  exact h.resolve_right (mt (c.prim.dvd_of_pow_eq_one i) nd)

lemma trace_mem (hx : x ∈ G) : ∑ i ∈ range r, (σ ^ i) x ∈ B := by
  rw [c.generate] at hx
  refine adj_induction (p := fun x => ∑ i ∈ range r, (σ ^ i) x ∈ B)
    (by simp) (fun _ _ a b => by simpa [sum_add_distrib] using add_mem a b)
    (fun a ha k => ?_) hx
  simp_rw [map_mul,map_pow,c.cycle_y,iterate_fixed (c.fixes _ ha),
    mul_pow,show ∀ i, (ζ ^ i) ^ k = (ζ ^ k) ^ i from fun i => pow_right_comm ζ i k]
  by_cases d : r ∣ k
  · obtain ⟨l,rfl⟩ := d
    refine sum_mem fun _ _ => ?_
    rw [pow_mul y]
    silk [c.base.box,c.root,c.branch]
  rw [←mul_sum,←sum_mul,c.phase d]
  simp

lemma fixed (hx : x ∈ G) (e : σ x = x) : x ∈ B := by
  have h : (r : F)*x ∈ B := by
    simpa [iterate_fixed e] using c.trace_mem hx
  silk [c.base.box,c.tame]

local notation "N" => Twist.run (Twist.norm r) σ

lemma norm_fixed (x : F) : σ (N x) = N x := by
  change σ (∏ i ∈ range r, (σ ^ i) x) = ∏ i ∈ range r, (σ ^ i) x
  simp_rw [map_prod, Rotor.next]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  rw [prod_range_succ,prod_range_succ',c.order,pow_zero]

lemma norm_dvd (hx : x ∈ G) : N x ∈ G * ⌜x⌝ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  change ∏ i ∈ range (k+1), (σ ^ i) x ∈ _
  rw [prod_range_succ',pow_zero]
  exact Span.mul_mem (c.box.prod_mem fun _ _ => c.cycle hx _) (mem_atom x)

lemma norm_mem (hx : x ∈ G) : N x ∈ B :=
  c.fixed (by silk [c.box,c.norm_dvd hx]) (c.norm_fixed _)

lemma bound_fixed (hx : x ∈ boundSpan G) (e : σ x = x) : x ∈ B := by
  obtain ⟨d,nd,h⟩ := c.box.mem_boundSpan.mp hx
  refine c.base.sealed.close ⟨N d, Twist.ne _ _ nd, fun k => ?_⟩
  refine c.fixed ?_ (by rw [map_mul,c.norm_fixed,map_pow,e])
  have hd : d ∈ G := by simpa using h 0
  silk [c.norm_dvd hd,c.box,h k]

lemma cycle_bound (hx : x ∈ boundSpan G) (i : ℕ) : (σ ^ i) x ∈ boundSpan G := by
  obtain ⟨d,nd,h⟩ := c.box.mem_boundSpan.mp hx
  exact c.box.mem_boundSpan.mpr ⟨(σ ^ i) d,(map_ne_zero _).mpr nd,
    fun k => by simpa using c.cycle (h k) i⟩

lemma bound_eigen (hx : x ∈ boundSpan G)
    {i : ℕ} (hi : i < r) (e : ζ ^ i * σ x = x) : x ∈ G := by
  rcases Nat.eq_zero_or_pos i with rfl | p
  · exact c.le (c.bound_fixed hx (by simpa using e))
  have hpow : x ^ r ∈ B := c.bound_fixed (c.box.box_boundSpan.pow_mem hx r) (by
    rw [map_pow]
    simpa [mul_pow,c.pow_cycle] using congrArg (· ^ r) e)
  have hd : y ^ i * x ∈ B := c.bound_fixed
    (by silk [c.y_mem,c.box.le_boundSpan,c.box.box_boundSpan])
    (by rw [map_mul,map_pow,c.turn,mul_pow,mul_comm (ζ^i),mul_assoc,e])
  have div : y ^ i * x ∈ ⌜y ^ r⌝ * B := c.radical _ hd (by
    rw [mul_pow, pow_right_comm]
    silk [c.base.box,c.branch])
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi.le
  rw [hj] at div
  silk [c.y_mem,c.ne,c.box,c.le,(y ^ i)⁻¹]

lemma bound_coeff (hx : x ∈ boundSpan G) {i : ℕ} (hi : i < r) :
    ∑ j ∈ range r, (ζ ^ i) ^ j * (σ ^ j) x ∈ G := by
  refine c.bound_eigen (sum_mem (fun j _ => ?_)) hi ?_
  · silk [c.cycle_bound hx j,c.root,c.le,c.box.le_boundSpan,c.box.box_boundSpan]
  simp_rw [map_sum,mul_sum,map_mul,map_pow,c.fixes_root,Rotor.next,←mul_assoc,←pow_succ']
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.pos.ne'
  rw [sum_range_succ,sum_range_succ',c.order,c.pow_cycle,pow_zero,pow_zero]

theorem sealed : Sealed G := by
  refine ⟨c.box,fun x hx => ?_⟩
  have h : ∑ i ∈ range r, ∑ j ∈ range r, (ζ ^ j) ^ i * (σ ^ j) x ∈ G := by
    refine sum_mem fun i hi => ?_
    simp_rw [show ∀ j, (ζ ^ j) ^ i = (ζ ^ i) ^ j from fun _ => pow_right_comm ..]
    exact c.bound_coeff (c.box.mem_boundSpan.mpr hx) (mem_range.mp hi)
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr c.pos)] at h
  · have : (r:F)*x ∈ G := by simpa using h
    silk [c.le,c.tame,c.box]
  intro j hj nz
  rw [←sum_mul,c.phase (fun d =>
    (mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)), zero_mul]

end Rotor

end OAI.NumberTheory.RankCircuits.XL.Silk
