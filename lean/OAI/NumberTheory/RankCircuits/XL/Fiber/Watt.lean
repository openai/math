module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Joule

/-!
# Leading-term local equation

On suitably ramified pages of depth one we check the local Petal
hypotheses for Mic: leading relation and generation. The relation
comes from the product of equations for all verticals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

private lemma split_prod {n : ℕ} {ζ : X} (p : 0 < n) (h : IsPrimitiveRoot ζ n) (x y : X) :
    x ^ n - y ^ n = ∏ i : Fin n, (x - ζ ^ i.val * y) := by
  rw [h.pow_sub_pow_eq_prod_sub_mul x y p]
  symm
  refine Finset.prod_bij (fun i _ => ζ ^ i.val) (fun i _ => ?_)
    (fun i _ j _ e => Fin.ext (h.pow_inj i.isLt j.isLt e)) ?_ (fun _ _ => rfl)
  · rw [Polynomial.mem_nthRootsFinset p,pow_right_comm,h.pow_eq_one,one_pow]
  have : NeZero n := ⟨p.ne'⟩
  intro a ha
  obtain ⟨i,l,e⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset p _).mp ha)
  exact ⟨⟨i,l⟩,Finset.mem_univ _,e⟩

private lemma volt_prod (q : Primes) (x y : X) :
    ∏ i : Fin (q.val+1), (alpha q ^ i.val * x - beta q ^ i.val * y) =
      alpha q ^ (∑ i : Fin (q.val+1), i.val) * (x ^ (q.val+1) - y ^ (q.val+1)) := by
  rw [split_prod (by omega) (glimmer_prim q),← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [mul_sub,← mul_assoc,← mul_pow,mul_comm (alpha q),glimmer_mul]

private lemma first_prod {ι : Type*} {m I : Span X} (mi : m * I ≤ I) (f g : ι → X)
    (a : ∀ i, g i ∈ I) (e : ∀ i, f i - g i ∈ m * I) (s : Finset ι) :
    (∏ i ∈ s, g i) ∈ I ^ s.card ∧ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ m * I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self]
    silk
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Finset.card_insert_of_notMem h,pow_succ']
    rw [← sub_add_sub_cancel (f i * _) (f i * ∏ j ∈ s, g j), ← mul_sub, ← sub_mul]
    silk [a i,e i]

private lemma divide_unit {R : Span X} {x y : X} (b : Box R) (n : y ≠ 0)
    (e : R * ⌜x⌝ = R * ⌜y⌝) : ∃ u, UnitAt R u ∧ x = u * y := by
  obtain ⟨u,h,rfl⟩ := mem_mul_atom.mp (show x ∈ R * ⌜y⌝ from by silk)
  exact ⟨u, by silk [u⁻¹,y⁻¹], rfl⟩

namespace Page

variable [FiberAPI] {A : Page q} {d : ℕ} (r : A.Ripe d)
include r

omit [FiberAPI] in
lemma Ripe.cycl {ζ : ℂ} (h : IsPrimitiveRoot ζ (q.val ^ A.n)) :
    v q (ζ-1) = v q A.π ^ (d * (q.val+1)) := by
  have e := v_pow_primitive q (by rw [r.depth]; decide) h
  rw [r.depth,pow_one,Nat.totient_prime q.2] at e
  apply (pow_left_inj₀ (by mist only) (by mist only) (Nat.sub_ne_zero_of_lt q.2.one_lt)).mp
  rw [e,pow_mul,← pow_mul _ (q.val+1),mul_comm (q.val+1),← fac,← map_pow,r.value]

lemma Ripe.wall {s : Reel q} {g : Kq q} (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) = (whirl s).w (A.z ^ (d * (q.val+1))) := by
  rw [rib,peg_w,← act_mul,act_e₁,dew_eq,ite_eq_left (line_eq.mp e.symm),
    ← neg_sub, AbsoluteValue.map_neg, map_pow,A.z_eq,Sail.const]
  exact r.cycl (char_primitive (a_unit (line_eq.mp e.symm)))

namespace Point.Knot

variable {x : A.Point} (k : x.Knot)
include k

lemma circuit :
    ∃ u, UnitAt x.R u ∧
      (∏ i : Fin (q.val+1), A.rib (rotor q ^ i.val)) = u * A.z ^ (d * (q.val+1)) := by
  apply divide_unit x.ring.box (pow_ne_zero _ A.nz)
  refine compare ?_ (A.safe.box.pow_mem A.zf _) ?_ ?_
  · exact A.safe.box.prod_mem (fun _ _ => A.peg_mem _)
  · intro s j
    have seat (g : Kq q) : s.w (A.rib g) = 1 := by
      obtain ⟨_,_,e⟩ := k.seen g
      have n : A.rib g ≠ 0 := by mist only [r.wall e,A.nz]
      exact A.peg_place n s (k.clear s j)
    rw [map_prod,map_pow,s.z,one_pow]
    exact Finset.prod_eq_one (fun _ _ => seat _)
  intro s _
  obtain ⟨i,c,u⟩ : ∃! i : Fin (q.val+1), line A.n s.1 = line A.n (rotor q ^ i.val) := by
    rw [r.depth]
    exact Rotor.cycle ..
  rw [map_prod,Fintype.prod_eq_single i,r.wall c]
  exact fun j n => rib_one (fun e => n (u j e))

/-- Multiply linearizations and apply the circuit product formula. -/
lemma watt :
    ∃ b, UnitAt x.R b ∧
      A.posY ^ (q.val+1) - A.posX ^ (q.val+1) - b * A.z ^ (d * (q.val+1)) ∈
        x.m * x.volt d ^ (q.val+1) := by
  have kit := x.volt_kit d
  have m (i : ℕ) :
      alpha q ^ i * A.posX - beta q ^ i * A.posY ∈ x.volt d := by silk [hub x]
  have e := (first_prod (m := x.m) (I := x.volt d) (by silk)
    (fun i : Fin (q.val+1) => A.rib (rotor q ^ i.val))
    (fun i => alpha q ^ i.val * A.posX - beta q ^ i.val * A.posY)
    (fun _ => m _) (fun _ => k.linear_rib r.depth d _) Finset.univ).2
  obtain ⟨u,hu,c⟩ := k.circuit r
  rw [volt_prod,c,Finset.card_univ,Fintype.card_fin] at e
  let t := alpha q ^ (∑ i : Fin (q.val+1), i.val)
  have ht : UnitAt x.R t := UnitAt.pow x.ring.box (hub x).1 _
  refine ⟨-(u / t), by silk, ?_⟩
  have f : (u * A.z ^ (d * (q.val+1)) - t * (A.posX ^ (q.val+1) - A.posY ^ (q.val+1))) / t ∈
      x.m * x.volt d ^ (q.val+1) := by
    change _ - t * _ ∈ _ at e
    silk
  rw [sub_div, mul_div_cancel_left₀ _ ht.ne] at f
  convert f using 1
  ring

lemma petal : Petal x.R x.m A.posX A.posY A.z d (q.val+1) where
  dp := r.pos
  big := Nat.succ_lt_succ q.2.pos
  tame := by silk [x.fine.nat_unit (cool_plus q),x.ring]
  ne := by silk [x.z,A.nz]
  gen := k.pos_gen
  relation := by
    obtain ⟨b,h,e⟩ := k.watt r
    exact ⟨1,b,by silk [x.ring],h,by rw [one_mul]; exact e⟩
  split _ m _ p := x.split m p

end Point.Knot
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
