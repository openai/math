module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Salve

import OAI.NumberTheory.RankCircuits.XL.Seed.Conductor

import OAI.NumberTheory.RankCircuits.XL.Seed.Couple

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Filter
open scoped ComplexConjugate

abbrev Scoreline := GQ → ℂ

def Tuned (split : Nat.Primes → Prop) (h : Scoreline) (C : ℚ) : Prop :=
  ∃ (E : Echo) (d : ℤ) (ε : ℂ), E ∈ Echo.organic ∧
    (∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+, E (q,k) = h (loc q (frob q)^k.val)) ∧
    h 1 = 2*d ∧ Mirror E d C ε ∧ Twirls split E d C ε

abbrev Census := Nat.Primes → (Scoreline →+ ℂ) → Prop

def Certified (split : Nat.Primes → Prop) (c : Census) (h : Scoreline) : Prop :=
  ∃ C, Tuned split h C ∧ ∀ p r, c p r → r h = padicValRat p C

variable {h h' : Scoreline} {s s' : Nat.Primes → Prop} {c : Census} {C D : ℚ}

namespace Tuned

lemma zero : Tuned s 0 1 :=
  ⟨0,0,1,zero_mem _,by simp,by simp,Mirror.zero,Twirls.zero⟩

lemma pos (a : Tuned s h C) : 0 < C := let ⟨_,_,_,_,_,_,m,_⟩ := a; m.pos

lemma add (a : Tuned s h C) (b : Tuned s h' D) : Tuned s (h+h') (C*D) := by
  obtain ⟨E,d,ε,o,f,n,m,t⟩ := a
  obtain ⟨E',d',ε',o',f',n',m',t'⟩ := b
  refine ⟨E+E',d+d',ε*ε',add_mem o o',?_,by simp [n,n',mul_add],m.add m',t.add t'⟩
  filter_upwards [f,f'] with q g k i
  rw [Echo.add_apply,g,k]; rfl

lemma neg (a : Tuned s h C) : Tuned s (-h) C⁻¹ := by
  obtain ⟨E,d,ε,o,f,n,m,t⟩ := a
  refine ⟨-E,-d,ε⁻¹,neg_mem o,?_,by simp [n],m.neg,t.neg⟩
  filter_upwards [f] with q g i
  rw [Echo.neg_apply,g]; rfl

lemma bare (a : Tuned s h C) : Tuned (fun _ ↦ False) h C :=
  let ⟨_,_,_,o,f,n,m,_⟩ := a
  ⟨_,_,_,o,f,n,m,Eventually.of_forall (fun _ ↦ False.elim)⟩

lemma bar (a : Tuned s h C) : Tuned (fun _ ↦ False) (fun g ↦ conj (h g)) C := by
  obtain ⟨E,d,ε,o,f,n,m,_⟩ := a
  refine ⟨E.bar,d,conj ε,Echo.bar_organic o,?_,by simp [n,map_ofNat],m.bar,
    Eventually.of_forall (fun _ ↦ False.elim)⟩
  filter_upwards [f] with q g i
  rw [Echo.bar_apply,g]

lemma unique (a : Tuned s h C) (b : Tuned s' h D) : C = D := by
  obtain ⟨E,d,ε,o,f,n,m,_⟩ := a
  obtain ⟨E',d',ε',o',f',n',m',_⟩ := b
  obtain rfl : d = d' := Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ (by norm_num) (n.symm.trans n'))
  have t : {q : Nat.Primes | ∀ k : ℕ+, E (q,k) = E' (q,k)}ᶜ.Finite :=
    (show ∀ᶠ q in cofinite, ∀ k, E (q,k) = E' (q,k) by
      filter_upwards [f,f'] with q e g i; rw [e,g])
  apply m.unique_conductor m' o o' t.toFinset
  rintro ⟨q,i⟩ h
  rw [Set.Finite.mem_toFinset,Set.notMem_compl_iff] at h
  exact h i

end Tuned

namespace Certified

lemma zero : Certified s c 0 :=
  ⟨1,Tuned.zero,by simp⟩

lemma add (a : Certified s c h) (b : Certified s c h') :
    Certified s c (h+h') :=
  let ⟨_,m,k⟩ := a; let ⟨_,m',k'⟩ := b
  ⟨_,m.add m',fun p r n ↦ by
    rw [map_add,k _ _ n,k' _ _ n,padicValRat.mul m.pos.ne' m'.pos.ne',Int.cast_add]⟩

lemma neg (a : Certified s c h) : Certified s c (-h) :=
  let ⟨_,m,k⟩ := a
  ⟨_,m.neg,fun p r n ↦ by rw [map_neg,k _ _ n,padicValRat.inv,Int.cast_neg]⟩

lemma sub (a : Certified s c h) (b : Certified s c h') :
    Certified s c (h-h') := by rw [sub_eq_add_neg]; exact a.add b.neg

lemma bill (a : Certified s c h) (b : Tuned s' h C) {p r} (k : c p r) :
    r h = padicValRat p C := let ⟨_,m,f⟩ := a; by rw [b.unique m,f _ _ k]

end Certified

variable (p : Nat.Primes)

def charge (n : ℕ) : Scoreline →+ ℂ where
  toFun f := f 1 - (∑ i ∈ Finset.range n, f (loc p (tau p)^i)) / n
  map_zero' := by simp
  map_add' := by intro f g; simp only [Pi.add_apply,Finset.sum_add_distrib]; ring

lemma charge_conj (n : ℕ) :
    charge p n (fun g ↦ conj (h g)) = conj (charge p n h) := by simp [charge]

lemma charge_one : charge p 1 h = 0 := by simp [charge]

open Gal

private lemma wave_nn {n : ℕ} (z : ℂ) (w : z^n = 1) :
    0 ≤ ((∑ i ∈ Finset.range n, z^i) / n).re := by
  rcases eq_or_ne z 1 with rfl|h
  · rcases eq_or_ne n 0 with rfl|h <;> simp_all
  rw [geom_sum_eq h, w]; simp

lemma charge_trace {n : ℕ} (hn : 0 < n) (R : GQ →* Mat ℂ)
    (e : R (loc p (tau p)) ^ n = 1) :
    (charge p n (fun g ↦ (R g).trace)).re ≤ 2 := by
  obtain ⟨x,y,_,_,_,w,t⟩ := roundPair _ ⟨n,hn,e⟩
  have a : x^n+y^n = 2 := by rw [← t,e]; simp
  have b : x^n*y^n = 1 := by rw [← mul_pow,w,← Matrix.det_pow,e,Matrix.det_one]
  have x1 : x^n = 1 := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination x^n*a-b
  rw [x1,one_mul] at b
  change Complex.re ((R 1).trace - _) ≤ _
  simp_rw [map_pow,t]
  rw [Finset.sum_add_distrib,add_div,map_one,show (1 : Mat ℂ).trace = 2 by simp,
    Complex.sub_re,Complex.add_re,Complex.re_ofNat]
  exact sub_le_self _ (add_nonneg (wave_nn x x1) (wave_nn y b))

def quartet (h : Scoreline) : Scoreline := fun g ↦ 2*(h g + conj (h g))

lemma Tuned.billed (a : Tuned s h C) (b : Certified s' c (quartet h))
    {n} (k : c p (charge p n)) :
    (charge p n h).re = padicValRat p C := by
  have m := a.bare.add a.bar
  rw [show quartet h = (h + (fun g ↦ conj (h g))) + (h + (fun g ↦ conj (h g))) by
    funext; simp [quartet,two_mul]] at b
  have e := b.bill (m.add m) k
  have nz : C ≠ 0 := a.pos.ne'
  rw [map_add,map_add,charge_conj,padicValRat.mul (mul_ne_zero nz nz) (mul_ne_zero nz nz),
    padicValRat.mul nz nz] at e
  have f := congrArg Complex.re e
  simp at f
  linarith

def mugshot {G : Type} [Group G] (π : GQ →* G) : Census := fun q r ↦
  (∀ g ∈ wild q, π (loc q g) = 1) ∧
  ∃ n : ℕ, 0 < n ∧ ¬ q.val ∣ n ∧ π (loc q (tau q)) ^ n = 1 ∧ charge q n = r

def sunny {G : Type} [Group G] (π : GQ →* G) (q : Nat.Primes) : Prop :=
  π (loc q (frob q)) = 1
