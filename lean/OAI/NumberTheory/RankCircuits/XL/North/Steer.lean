module
public import OAI.NumberTheory.RankCircuits.XL.North.Squall
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Group

/-! # Coprime affine actions and gentle conjugacy -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section affine

private lemma prime_fixed {X : Type*} [Finite X] (f : X → X) {q : ℕ} (hq : q.Prime)
    (hp : f^[q] = id) (h : ¬q ∣ Nat.card X) : ∃ x, f x = x := by
  let := Fintype.ofFinite X
  let e : Equiv.Perm X :=
    ⟨f, f^[q-1], fun x => by rw [← iterate_succ_apply, Nat.succ_eq_add_one,Nat.sub_add_cancel hq.one_lt.le,hp]; rfl,
      fun x => by rw [← iterate_succ_apply' f, Nat.succ_eq_add_one,Nat.sub_add_cancel hq.one_lt.le,hp]; rfl⟩
  have hpe : e ^ q ^ 1 = 1 := by
    rw [pow_one]
    ext x
    rw [Equiv.Perm.coe_pow]
    exact congrFun hp x
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.exists_fixed_point_of_prime (by rwa [← Nat.card_eq_fintype_card]) hpe

variable {G : Type*} [Group G]

private lemma stable_card_dvd (S : Set G) (hs : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x * y⁻¹ * z ∈ S) : Nat.card S ∣ Nat.card G := by
  obtain ⟨b,hb⟩ := hs
  let H : Subgroup G :=
    { carrier := {x | x*b ∈ S}
      one_mem' := by simpa
      mul_mem' := by
        intro x y hx hy
        change x * y * b ∈ S
        convert h (x*b) hx b hb (y*b) hy using 1; group
      inv_mem' := by
        intro x hx
        change x⁻¹*b ∈ S
        convert h b hb (x*b) hx b hb using 1; group }

  let e : H ≃ S := (Equiv.mulRight b).subtypeEquiv (fun _ => Iff.rfl)
  rw [← Nat.card_congr e]
  exact H.card_subgroup_dvd_card

theorem coprime_affine_fixed [Finite G] (f : G → G) (n : ℕ)
    (h : ∀ x y z, f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z)
    (hn : 0 < n) (hp : f^[n] = id) (hc : n.Coprime (Nat.card G)) :
    ∃ x, f x = x := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain rfl | h1 := eq_or_ne n 1
    · exact ⟨1, congrFun (by simpa using hp : f = id) 1⟩
    obtain ⟨q,hq,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    rw [Nat.coprime_mul_iff_left] at hc
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hqi (i : ℕ) (x y z) :
        f^[i] (x*y⁻¹*z) = f^[i] x * (f^[i] y)⁻¹ * f^[i] z := by
      induction i with
      | zero => rfl
      | succ i hi => simp only [iterate_succ_apply',hi,h]
    let S := {x | f^[q] x = x}
    have hs : S.Nonempty := ih m (lt_mul_of_one_lt_left hm hq.one_lt)
      _ (hqi q) hm ((iterate_mul f q m).symm.trans hp) hc.2

    have hd := stable_card_dvd S hs (fun x hx y hy z hz => by
      simp [S,hqi,show f^[q] x = x from hx,show f^[q] y = y from hy,
        show f^[q] z = z from hz])
    let k (x : S) : S :=
      ⟨f x, show f^[q] (f x) = f x by
        rw [← iterate_succ_apply, iterate_succ_apply', show f^[q] x = x from x.2]⟩
    have hpk : k^[q] = id := funext fun x => Subtype.ext
      (((show Semiconj Subtype.val k f from fun _ => rfl).iterate_right q x).trans x.2)
    obtain ⟨x,hx⟩ := prime_fixed k hq hpk (fun d => hq.coprime_iff_not_dvd.mp hc.1 (d.trans hd))
    exact ⟨x,congrArg Subtype.val hx⟩

lemma conjugate_coprime (H : Subgroup G) [Finite H] [H.Normal]
    (a b : G) (hd : a/b ∈ H) (n : ℕ) (hn : 0 < n) (ha : a^n = 1) (hb : b^n = 1)
    (hc : n.Coprime (Nat.card H)) : ∃ x ∈ H, x*b*x⁻¹ = a := by
  let f (x : H) : H := ⟨a * x.val * b⁻¹, by
    rw [show a * x.val * b⁻¹ = a/b * (b*x.val*b⁻¹) by rw [div_eq_mul_inv]; group]
    exact H.mul_mem hd (Subgroup.Normal.conj_mem inferInstance _ x.2 b)⟩

  have hf (x y z : H) : f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z := by
    ext
    dsimp [f]
    group
  have he (x : H) (i : ℕ) : (f^[i] x).val = a^i * x.val * (b^i)⁻¹ := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [iterate_succ_apply']
      change a * (f^[i] x).val * b⁻¹ = _
      rw [hi]
      group
  obtain ⟨x,hx⟩ := coprime_affine_fixed f n hf hn (funext fun x => Subtype.ext (by simp [he,ha,hb])) hc
  have e : a*x.val*b⁻¹ = x.val := congrArg Subtype.val hx
  exact ⟨x,x.2, by rw [← mul_inv_eq_iff_eq_mul.mp e]; group⟩

end affine

variable {p} {a b : GLoc p}

private lemma gentle_close (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p)
    (N : OpenNormalSubgroup (GLoc p)) :
    ∃ x ∈ wild p, (x*b*x⁻¹)/a ∈ N := by
  let ρ := QuotientGroup.mk' N.toSubgroup
  let H := (wild p).map ρ
  have : H.Normal := Subgroup.Normal.map inferInstance ρ (QuotientGroup.mk'_surjective _)
  have hc : Continuous ρ := QuotientGroup.continuous_mk
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (wild_image_pro_p ρ hc)
  obtain ⟨n,hn,hna⟩ := ha.image ρ hc
  obtain ⟨m,hm,hmb⟩ := hb.image ρ hc
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := conjugate_coprime H (ρ a) (ρ b)
    ⟨_,hd,map_div ρ a b⟩ (n*m)
    (Nat.mul_pos (Nat.pos_of_ne_zero (level_ne_zero hn)) (Nat.pos_of_ne_zero (level_ne_zero hm)))
    (by rw [pow_mul,hna,one_pow])
    (by rw [mul_comm,pow_mul,hmb,one_pow]) (by
      show Nat.Coprime (n*m) (Nat.card ((wild p).map ρ))
      rw [hk]
      apply Nat.Coprime.pow_right
      exact (p.2.coprime_iff_not_dvd.mpr (by rwa [p.2.dvd_mul,not_or, and_iff_left hm])).symm)
  refine ⟨x,hx,(QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp ?_⟩
  change ρ _ = 1
  rw [map_div,map_mul,map_mul,map_inv,e,div_eq_mul_inv,mul_inv_cancel]

lemma gentle_conjugate (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p) :
    ∃ x ∈ wild p, x*b*x⁻¹ = a := by
  let S := Set.range fun x : wild p => (x.val*b*x.val⁻¹)/a
  have hc : IsClosed S := (isCompact_range (by fun_prop)).isClosed
  have hone : (1 : GLoc p) ∈ S := by
    by_contra h
    obtain ⟨N,hN⟩ := gal_small_normal (hc.isOpen_compl.mem_nhds h)
    obtain ⟨x,hx,e⟩ := gentle_close ha hb hd N
    exact hN e ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hone
  exact ⟨x,x.2,div_eq_one.mp hx⟩

lemma Gentle.pow (ha : Gentle a) (m : ℕ) : Gentle (a^m) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha x
  exact ⟨n,hn,by rw [pow_right_comm]; exact gal_pow_all e m⟩

lemma Gentle.conj (ha : Gentle a) (f : GLoc p) : Gentle (f*a*f⁻¹) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha (f⁻¹ x)
  exact ⟨n,hn,by rw [conj_pow,AlgEquiv.mul_apply,AlgEquiv.mul_apply,e]; simp⟩

lemma pair_spec (p : Nat.Primes) : PairSpec p (frob p) (tau p) := by
  obtain ⟨t,ht,hg,he⟩ := gentle_tide p
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨x,hx,e⟩ := gentle_conjugate (hg.pow (p : ℕ)) (hg.conj f)
    (div_wild ((inertia p).pow_mem ht _) (Subgroup.Normal.conj_mem inferInstance t ht f)
      (fun n _ => by rw [tame_pow ht,hf.tame_conj ht]))
  apply pair_spec_of_exists
  refine ⟨x*f,t,?_,ht,hg,?_,?_⟩
  · apply (air_eq_drift p).mp
    rw [map_mul, (air_eq_one p).mpr (wild_le_inertia p hx),one_mul,(air_eq_drift p).mpr hf]
  · intro n hn y hy
    rw [tame_action ht hn hy,he n hn,
      root_one (via_primitive p (level_ne_zero hn)).pow_eq_one]
  · rw [← e]
    group
