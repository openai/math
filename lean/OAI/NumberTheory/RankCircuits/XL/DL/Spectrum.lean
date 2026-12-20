module
public import OAI.NumberTheory.RankCircuits.XL.DL.Whistle
public import OAI.NumberTheory.RankCircuits.XL.DL.Spin
public import OAI.NumberTheory.RankCircuits.XL.DL.Weyl
public import Mathlib.RepresentationTheory.Character

/-!
# The finite spectrum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

def Plain {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (r : Representation R (G q) V) : Prop := ∀ s, r (scalar s) = 1

structure Noble (K : Type) [Field K] (q : Primes) where
  V : Type
  [add : AddCommGroup V]
  [space : Module K V]
  [finite : FiniteDimensional K V]
  r : Representation K (G q) V
  plain : Plain r
  detects : ∀ x, Flat r x → x = 0
  [nontrivial : Nontrivial V]
  [simple : Representation.IsIrreducible r]

attribute [instance] Noble.add Noble.space Noble.finite Noble.nontrivial Noble.simple

namespace Noble

variable {K : Type} [Field K] (N : Noble K q)

local notation "Tr" => LinearMap.trace K N.V
abbrev χ : G q → K := N.r.character

theorem central : Central N.χ where
  conj h := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact (N.r.char_conj ..).symm
  scalar' X s := by simp [χ, Representation.character,map_mul,N.plain s]

theorem D_pow (S : Strings q) : N.r S.D ^ n q = 1 := by
  rw [← map_pow,S.D_pow,map_one]

theorem B_pow (S : Strings q) : N.r S.B ^ m q = 1 := by
  obtain ⟨s,e⟩ := S.B_pow
  rw [← map_pow,e,N.plain]


theorem D_symm (S : Strings q) : Mirrors (N.r S.D) (n q) := by
  intro i hi
  rw [← map_pow,← map_pow]
  exact N.central.symm_pow (S.D_pow.trans (map_one scalar).symm) hi

theorem B_symm (S : Strings q) : Mirrors (N.r S.B) (m q) := by
  obtain ⟨s,e⟩ := S.B_pow
  intro i hi
  rw [← map_pow,← map_pow]
  exact N.central.symm_pow e hi

def e : End K N.V := (q.val : K)⁻¹ • whistle N.r

def rank : ℕ := finrank K (LinearMap.range N.e)

variable (S : Strings q)
include S in
theorem trace_whistle : Tr (whistle N.r) = N.χ 1 - N.χ (u q) := by
  rw [whistle,map_bite,bite,← Equiv.sum_comp (Equiv.ofBijective _ S.a_bij)]
  change ∑ i : Fin (n q), (N.χ (diagA (S.a ^ i.val)) - N.χ (diagA (S.a ^ i.val) * u q)) = _
  simp_rw [map_pow]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Fin.val_zero,pow_zero,one_mul]
  · intro i _ ne
    exact sub_eq_zero.mpr (N.central.conj (S.D_upper ne 1)).symm

variable [CharZero K]

theorem whistle_eq : whistle N.r = (q.val : K) • N.e := by
  rw [e,smul_smul,mul_inv_cancel₀ (NeZero.ne _),one_smul]

theorem idem : N.e * N.e = N.e := by
  unfold e
  rw [smul_mul_assoc,mul_smul_comm,whistle_sq,inv_smul_smul₀ (NeZero.ne _)]

include S in
theorem χ_u : N.χ (u q) = N.χ 1 - q.val * (N.rank : K) := by
  have w := N.trace_whistle S
  rw [N.whistle_eq,map_smul,trace_idem N.idem,smul_eq_mul] at w
  unfold rank; rw [w]; abel

theorem rank_pos : 0 < N.rank := by
  by_contra! h
  have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (show finrank K (LinearMap.range N.e) = 0 from Nat.eq_zero_of_le_zero h))
  obtain ⟨x,hx⟩ := exists_ne (0 : N.V)
  apply hx
  apply N.detects
  exact flat_of_silent N.r (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (fun g => by rw [N.whistle_eq,z,smul_zero]; rfl)

/-- Spectrum slots: split and nonsplit tags. -/
def slots (K : Type) [Field K] (q : Primes) : Finset (K ⊕ K) :=
  (circle K (n q)).disjSum (circle K (m q))

def dev : K ⊕ K → ℤ
  | .inl a => freq (N.r S.D) (n q) a - (N.rank : ℤ)
  | .inr a => (N.rank : ℤ) - freq (N.r S.B) (m q) a

variable [IsAlgClosed K]

theorem sum_dev :
    ∑ x ∈ slots K q, N.dev S x = 2 * (N.rank : ℤ) := by
  rw [slots,sum_disjSum]
  simp only [dev,sum_sub_distrib, ← Nat.cast_sum,
    sum_freq (N.D_pow S), sum_freq (N.B_pow S),sum_const,
    card_circle,nsmul_eq_mul]
  push_cast
  rw [cast_n,cast_m]
  ring

theorem sum_dev_sq :
    ∑ x ∈ slots K q, (N.dev S x)^2 = 2 := by
  have : Invertible (Nat.card (G q) : K) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have norm : (Nat.card (G q) : K)⁻¹ * ∑ X : G q, N.χ X ^ 2 = 1 := by
    have c := Representation.card_inv_mul_sum_char_mul_char_eq_finrank N.r N.r
    change _ * ∑ X, N.χ X * N.χ X⁻¹ = _ at c
    simp_rw [N.central.inv] at c
    simpa only [sq,Representation.IsIrreducible.finrank_intertwiningMap_self,
      Nat.cast_one] using c
  have ce : Central (fun X => N.χ X ^ 2) :=
    ⟨fun k => by rw [N.central.conj k],fun _ _ => by rw [N.central.scalar']⟩
  have du : (2 * (q.val : K)⁻¹) * (N.χ (u q)^2 - N.χ 1^2) =
      2 * (q.val * (N.rank : K)^2 - 2 * N.χ 1 * N.rank) := by
    have : (q.val : K) ≠ 0 := NeZero.ne _
    rw [N.χ_u S]; field_simp; ring
  have parse (X : G q) {r} [NeZero r] (h : N.r X ^ r = 1) (s : Mirrors (N.r X) r) :
      (r : K)⁻¹ * ∑ i ∈ range r, N.χ (X ^ i)^2 =
      ∑ a ∈ circle K r, (freq (N.r X) r a : K)^2 := by
    simp_rw [χ, Representation.character, map_pow]
    exact parseval h s
  have w := ce.weyl S
  rw [norm, mul_one, du, parse _ (N.D_pow S) (N.D_symm S),
    parse _ (N.B_pow S) (N.B_symm S),
    show N.χ 1 = _ from N.r.char_one] at w
  apply Int.cast_injective (α:=K)
  rw [slots,sum_disjSum]
  simp only [dev]
  push_cast
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const,nsmul_eq_mul,card_circle,cast_n,cast_m]
  rw [← Nat.cast_sum, ← Nat.cast_sum,sum_freq (N.D_pow S),sum_freq (N.B_pow S)]
  linear_combination -w

theorem rank_one_and_binary :
    N.rank = 1 ∧ ∀ x ∈ slots K q, N.dev S x = 0 ∨ N.dev S x = 1 := by
  have le x (_ : x ∈ slots K q) : N.dev S x ≤ (N.dev S x)^2 := by
    rcases le_or_gt (N.dev S x) 0 with a|a
    · exact a.trans (sq_nonneg _)
    · nlinarith [show 1 ≤ N.dev S x by omega]
  have h := sum_le_sum le
  rw [N.sum_dev,N.sum_dev_sq] at h
  have one : N.rank = 1 := by have := N.rank_pos; omega
  refine ⟨one,fun x hx => ?_⟩
  have k := (sum_eq_sum_iff_of_le le).mp
    (by rw [N.sum_dev,N.sum_dev_sq,one]; norm_num) x hx
  exact (mul_eq_zero.mp (show (N.dev S x) * (N.dev S x - 1) = 0 by linarith)).imp
    id sub_eq_zero.mp

include S in
theorem rank_one : N.rank = 1 := by
  -- S argument retained to supply the torus
  exact (N.rank_one_and_binary S).1

omit [IsAlgClosed K] in
theorem ones :
    N.dev S (.inl 1) = N.dev S (.inr 1) := by
  have z : ∑ g : G q, N.r g = 0 := by
    ext x
    refine N.detects _ fun g _ => ?_
    rw [← End.mul_apply,mul_sum]
    simp_rw [← map_mul]
    rw [show ∑ i, N.r (g * i) = ∑ i, N.r i from
      Equiv.sum_comp (Equiv.mulLeft g) (fun i => N.r i)]
  have z' : ∑ g : G q, N.χ g = 0 := by
    unfold χ Representation.character; rw [← map_sum,z,map_zero]
  have u0 : (2 * (q.val : K)⁻¹) * (N.χ (u q) - N.χ 1) = -(2 * N.rank) := by
    have : (q.val : K) ≠ 0 := NeZero.ne _
    rw [N.χ_u S]; field_simp; ring
  have av (X : G q) {r : ℕ} [NeZero r] (h : N.r X ^ r = 1) :
      (r : K)⁻¹ * ∑ i ∈ range r, N.χ (X ^ i) = freq (N.r X) r 1 := by
    simp [χ, Representation.character,map_pow,
      freq_formula h (mem_circle.mpr (one_pow _))]
  have w := N.central.weyl S
  rw [z',mul_zero,mul_zero,av _ (N.D_pow S),av _ (N.B_pow S),u0] at w
  apply Int.cast_injective (α:=K)
  rw [dev,dev]; push_cast
  linear_combination -w

open Classical

def labels : Finset (K ⊕ K) := (slots K q).filter (N.dev S · = 1)

theorem labels_count : #(N.labels S) = 2 := by
  have e : ∑ x ∈ N.labels S, (1 : ℤ) = ∑ x ∈ slots K q, N.dev S x := by
    rw [labels,sum_filter]
    exact sum_congr rfl fun x hx => by
      rcases (N.rank_one_and_binary S).2 x hx with h|h <;> simp [h]
  rw [N.sum_dev,N.rank_one S] at e
  simp at e; exact_mod_cast e

abbrev color : K ⊕ K → K := Sum.elim id id

omit [CharZero K] [IsAlgClosed K] in
theorem color_ne {x} (h : x ∈ N.labels S) : color x ≠ 0 := by
  have m := (mem_filter.mp h).1
  cases x with
  | inl a => exact circle_ne (inl_mem_disjSum.mp m)
  | inr a => exact circle_ne (inr_mem_disjSum.mp m)

omit [IsAlgClosed K] in
theorem color_inv {x} (h : x ∈ N.labels S) :
    ∃ y ∈ N.labels S, color y = (color x)⁻¹ := by
  obtain ⟨m,d⟩ := mem_filter.mp h
  cases x with
  | inl a =>
    have k := inl_mem_disjSum.mp m
    refine ⟨.inl a⁻¹,mem_filter.mpr ⟨inl_mem_disjSum.mpr (circle_inv k),?_⟩,rfl⟩
    rw [dev,freq_inv (N.D_pow S) (N.D_symm S) k]; exact d
  | inr a =>
    have k := inr_mem_disjSum.mp m
    refine ⟨.inr a⁻¹,mem_filter.mpr ⟨inr_mem_disjSum.mpr (circle_inv k),?_⟩,rfl⟩
    rw [dev,freq_inv (N.B_pow S) (N.B_symm S) k]; exact d

theorem pair {x} (h : x ∈ N.labels S) :
    ∃ y, x ≠ y ∧ N.labels S = {x,y} ∧ color y = (color x)⁻¹ := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show #((N.labels S).erase x) = 1 by
    rw [card_erase_of_mem h,N.labels_count])
  obtain ⟨ne,hy⟩ := mem_erase.mp (show y ∈ (N.labels S).erase x by simp [e])
  have set : N.labels S = {x,y} := by rw [← e,insert_erase h]
  refine ⟨y,ne.symm,set,?_⟩
  have k : Sum.inl 1 ∈ N.labels S ↔ Sum.inr 1 ∈ N.labels S := by
    simp [labels,slots,N.ones S]
  by_cases a : Sum.inl 1 ∈ N.labels S
  · have b := k.mp a
    simp [set] at a b
    rcases a with rfl|rfl <;> rcases b with b|b <;> cases b <;> simp [color]
  have neg {z} (hz : z ∈ N.labels S) (eq : color z = (color z)⁻¹) :
      color z = -1 := by
    have ne : color z ≠ 1 := by
      cases z with
      | inl _ => exact fun e => a (by cases e; exact hz)
      | inr _ => exact fun e => a (k.mpr (by cases e; exact hz))
    have r : color z * color z = 1 := by
      nth_rw 2 [eq]; exact mul_inv_cancel₀ (N.color_ne S hz)
    have : (color z - 1) * (color z + 1) = 0 := by linear_combination r
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne))
  obtain ⟨u,hu,i⟩ := N.color_inv S h
  obtain ⟨v,hv,j⟩ := N.color_inv S hy
  simp [set] at hu hv
  rcases hu with xu|yu
  · rcases hv with xv|yv
    · rw [xv] at j; rw [j,inv_inv]
    · rw [xu] at i; rw [yv] at j
      rw [neg h i, neg hy j, inv_neg,inv_one]
  · rwa [← yu]

/-- Spectral moments. -/
def moment (i : ℕ) : K := ∑ x ∈ N.labels S, color x ^ i

def point : K := N.moment S 1

theorem moment_at {x} (h : x ∈ N.labels S) (i : ℕ) :
    N.moment S i = color x ^ i + (color x)⁻¹ ^ i := by
  obtain ⟨y,ne,e,k⟩ := N.pair S h
  simp [moment,e,ne,k]

theorem point_at {x} (h : x ∈ N.labels S) :
    N.point S = color x + (color x)⁻¹ := by simpa [point] using N.moment_at S h 1

theorem difference (i : ℕ) :
    N.χ (S.D ^ i) - N.χ (S.B ^ i) =
    N.moment S i + (if n q ∣ i then (n q : K) else 0) -
      (if m q ∣ i then (m q : K) else 0) := by
  have e : N.moment S i = ∑ x ∈ slots K q, color x ^ i * (N.dev S x : K) := by
    rw [moment,labels,sum_filter]
    exact sum_congr rfl fun x hx => by
      rcases (N.rank_one_and_binary S).2 x hx with h|h <;> simp [h]
  rw [e,slots,sum_disjSum]
  unfold χ Representation.character
  rw [map_pow,map_pow N.r, expand_trace (N.D_pow S),expand_trace (N.B_pow S)]
  simp only [color,Sum.elim_inl,Sum.elim_inr,id_eq,dev,N.rank_one S]
  push_cast
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_circle_pow]
  ring

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
