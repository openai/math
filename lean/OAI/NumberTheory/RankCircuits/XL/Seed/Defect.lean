module

public import Mathlib.Data.ZMod.Basic

public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.GroupTheory.OrderOfElement
public import OAI.NumberTheory.RankCircuits.XL.Seed.Dance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Defects in cyclic cohomology. -/

variable {G A : Type*} [Group G] [Finite G] [AddCommGroup A]

abbrev Slice (U V : AddSubgroup A) := U ⧸ (V.addSubgroupOf U)

def slice (U V : AddSubgroup A) : U →+ Slice U V :=
  QuotientAddGroup.mk' _

lemma slice_zero {U V : AddSubgroup A} (x : U) :
    slice U V x = 0 ↔ x.val ∈ V := QuotientAddGroup.eq_zero_iff _

namespace Dance

variable (r : Dance G A) (Q : Subgroup G)

abbrev Plus := Slice (r.fixed Q) (r.sweep Q).range

abbrev Minus (g : G) := Slice (r.sweep Q).ker (r.delta g).range

def plus := slice (r.fixed Q) (r.sweep Q).range
def minus (g : G) := slice (r.sweep Q).ker (r.delta g).range

open AddSubgroup

lemma defect_size [Finite A] {g : G} (gen : Subgroup.zpowers g = Q) :
    Nat.card (r.Plus Q) = Nat.card (r.Minus Q g) := by
  have h := relIndex_mul_index (r.delta_zero Q (gen ▸ Subgroup.mem_zpowers g))
  have e : (r.delta g).ker = r.fixed Q := by rw [← gen,r.fixed_powers]
  rw [index_ker,index_range,e,mul_comm] at h
  have k := relIndex_mul_relIndex ⊥ _ _ bot_le (r.sweep_le Q)
  rw [relIndex_bot_left,relIndex_bot_left] at k
  exact mul_left_cancel₀ Nat.card_pos.ne' (k.trans h.symm)

lemma defect_vanish [Finite A] {g : G} (gen : Subgroup.zpowers g = Q) :
    r.fixed Q ≤ (r.sweep Q).range ↔ (r.sweep Q).ker ≤ (r.delta g).range := by
  rw [← relIndex_eq_one,← relIndex_eq_one]
  change Nat.card (r.Plus Q) = 1 ↔ Nat.card (r.Minus Q g) = 1
  rw [r.defect_size Q gen]

omit [Finite G] in
lemma delta_le {g h : G} (m : h ∈ Subgroup.zpowers g) :
    (r.delta h).range ≤ (r.delta g).range := by
  let U : Subgroup G :=
    { carrier := {k | ∀ x, r k x - x ∈ (r.delta g).range}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {k l} a b x ↦ by
        rw [r.mul, ← sub_add_sub_cancel _ (r l x)]
        exact add_mem (a _) (b _)
      inv_mem' := fun {k} a x ↦ by simpa using neg_mem (a (r k⁻¹ x)) }
  have u : Subgroup.zpowers g ≤ U := Subgroup.zpowers_le.mpr (fun x ↦ ⟨x,rfl⟩)
  rintro _ ⟨x,rfl⟩; exact u m x

lemma card_delta {g : G} (gen : Subgroup.zpowers g = Q) {x : A} (h : r.sweep Q x = 0) :
    Nat.card Q • x ∈ (r.delta g).range := by
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const,
    ← sub_zero (∑ _ : Q, x), ← h, sweep_apply, ← Finset.sum_sub_distrib]
  exact sum_mem fun k _ ↦ r.delta_le (gen.symm ▸ k.2)
    (neg_sub (r k x) x ▸ neg_mem (show r k x - x ∈ (r.delta k).range from ⟨x,rfl⟩))

lemma cop_mem {d n : ℕ} (h : d.Coprime n) {U : AddSubgroup A} {x : A}
    (a : d • x ∈ U) (b : n • x ∈ U) : x ∈ U := by
  rw [← QuotientAddGroup.eq_zero_iff] at a b ⊢
  rw [QuotientAddGroup.mk_nsmul] at a b
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (addOrderOf_dvd_of_nsmul_eq_zero a) (addOrderOf_dvd_of_nsmul_eq_zero b))

lemma transfer [Finite A] {g : G} (gen : Subgroup.zpowers g = Q)
    {e : A →+ A} (sync : r.Sync r e) {d : ℕ}
    (idem : ∀ x, e (e x) = d • e x) (cop : d.Coprime (Nat.card Q))
    (minusH : ∀ x, r.sweep Q x = 0 → e x ∈ (r.delta g).range) :
    ∀ x ∈ r.fixed Q, e x ∈ (r.sweep Q).range := by
  let s := r.sub sync.stable_range
  have vk : s.Sync r e.range.subtype := r.sync_sub sync.stable_range
  have mv : (s.sweep Q).ker ≤ (s.delta g).range := by
    intro x (hx : s.sweep Q x = 0)
    obtain ⟨y,hy⟩ := minusH (e.range.subtype x) (by simpa only [hx,map_zero] using
      (vk.map_sweep Q x).symm)
    refine cop_mem (cop.mul_left cop) ?_ (s.card_delta Q gen hx)
    refine ⟨⟨e y,y,rfl⟩,Subtype.ext ?_⟩
    change (r.delta g) y = e x.val at hy
    change r g (e y) - e y = (d*d) • x.val
    obtain ⟨z,hz⟩ := x.2
    rw [← sync, ← map_sub, ← delta_apply,hy,← hz,idem,idem,mul_smul]
  intro x hx
  obtain ⟨a,ha⟩ := (s.defect_vanish Q gen).mpr mv
    (show (⟨e x,x,rfl⟩ : e.range) ∈ s.fixed Q from
      fun k hk ↦ Subtype.ext (sync.map_fixed hx k hk))
  exact ⟨a, (vk.map_sweep Q a).symm.trans (congrArg Subtype.val ha)⟩

lemma minus_surj (g : G) : Function.Surjective (r.minus Q g) :=
  QuotientAddGroup.mk'_surjective _

lemma plus_surj : Function.Surjective (r.plus Q) := QuotientAddGroup.mk'_surjective _

lemma minus_zero (g : G) (x) :
    r.minus Q g x = 0 ↔ x.val ∈ (r.delta g).range := slice_zero _

lemma plus_zero (x) : r.plus Q x = 0 ↔ x.val ∈ (r.sweep Q).range := slice_zero _

lemma central_sweep {z : G} (hz : ∀ g ∈ Q, Commute z g) (x : A) :
    r z (r.sweep Q x) = r.sweep Q (r z x) := by
  let := Fintype.ofFinite Q
  simp only [sweep_apply,map_sum,fun g : Q ↦ r.commute (hz _ g.2)]

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

structure Short (r : Dance G A) (s : Dance G B) (t : Dance G C)
    (i : A →+ B) (p : B →+ C) : Prop where
  left : r.Sync s i
  right : s.Sync t p
  inj : Function.Injective i
  surj : Function.Surjective p
  exact : ∀ b, p b = 0 ↔ ∃ a, i a = b

namespace Short

variable {r} {s : Dance G B} {t : Dance G C} {i : A →+ B} {p : B →+ C}
variable (ses : Short r s t i p)

include ses

omit [Finite G] in
lemma vanish (a : A) : p (i a) = 0 := (ses.exact _).mpr ⟨_,rfl⟩

/-- If a subgroup module carries an invariant integer coordinate,
and the coordinate function attains all integers on preimages of
sweeps, then a lower bound for the quotient's cyclic defects results.
If sharp, negative defect is detected by the coordinate. -/
lemma detects [Finite C] {g : G} (gen : Subgroup.zpowers g = Q)
    (mark : A →+ ℤ) (inv : ∀ h a, mark (r h a) = mark a)
    (hits : ∀ m, ∃ a, mark a = m ∧ i a ∈ (s.sweep Q).range) :
    Nat.card Q ≤ Nat.card (t.Plus Q) ∧
    (Nat.card (t.Plus Q) ≤ Nat.card Q →
      ∀ z : G, (∀ h ∈ Q, Commute z h) →
      ∀ c, t.sweep Q c = 0 → t z c - c ∈ (t.delta g).range) := by
  let k := ZMod (Nat.card Q)
  have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  let u := t.minus Q g
  have mark_zero (b) (a) (e : i a = s.sweep Q b)
      (v : p b ∈ (t.delta g).range) : (mark a : k) = 0 := by
    obtain ⟨c,hc⟩ := v
    obtain ⟨y,rfl⟩ := ses.surj c
    obtain ⟨d,hd⟩ := (ses.exact (b-s.delta g y)).mp (by
      rw [map_sub,delta_apply,map_sub,ses.right,← delta_apply,hc,sub_self])
    have ea : r.sweep Q d = a := ses.inj (by
      rw [ses.left.map_sweep,hd,map_sub,delta_apply,map_sub,
        sweep_act _ _ (gen ▸ Subgroup.mem_zpowers g),sub_self,sub_zero,e])
    let := Fintype.ofFinite Q
    rw [← ea,sweep_apply,map_sum]
    simp only [inv,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card]
    simp only [k,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  choose a ma ha using (fun x : ZMod (Nat.card Q) ↦ hits (↑x.val))
  choose b hb using ha
  let c (x : k) : (t.sweep Q).ker := ⟨p (b x), by
    rw [AddMonoidHom.mem_ker, ← ses.right.map_sweep, hb,ses.vanish]⟩
  have unique (x : k) (d : (t.sweep Q).ker) (y : B) (l : A)
      (eq : u (c x) = u d) (e : p y = d) (f : i l = s.sweep Q y) :
      x = (mark l : k) := by
    have key := mark_zero (b x-y) (a x-l) (by rw [map_sub,map_sub,hb,f]) (by
      rw [map_sub,e]
      exact (t.minus_zero Q g (c x-d)).mp
        (show u _ = _ from by rw [map_sub,eq,sub_self]))
    simpa [ma,k, sub_eq_zero] using key
  have inj : Function.Injective (u ∘ c) := by
    intro x y eq
    simpa [ma,k] using unique x (c y) (b y) (a y) eq rfl (hb _).symm
  rw [t.defect_size Q gen]
  have ck : Nat.card k = Nat.card Q := by simp [k,Nat.card_eq_fintype_card,ZMod.card]
  have le := Nat.card_le_card_of_injective _ inj
  refine ⟨ck.symm.trans_le le, fun ge z hz d hd ↦ ?_⟩
  have surj := (inj.bijective_of_nat_card_le (ge.trans_eq ck.symm)).surjective
  have eq (y : B) (l : A) (D : (t.sweep Q).ker) (e : p y = D) (f : i l = s.sweep Q y) :
      u D = u (c (mark l)) := by
    obtain ⟨x,hx⟩ := surj (u D)
    rw [← unique x D y l hx e f]
    exact hx.symm
  obtain ⟨y,hy⟩ := ses.surj d
  obtain ⟨l,hl⟩ := (ses.exact (s.sweep Q y)).mp (by rw [ses.right.map_sweep,hy,hd])
  let D : (t.sweep Q).ker := ⟨d,hd⟩
  let Z : (t.sweep Q).ker := ⟨t z d, by
    rw [AddMonoidHom.mem_ker, ← t.central_sweep Q hz, hd, map_zero]⟩
  exact (t.minus_zero Q g (Z-D)).mp (show u (Z-D) = 0 from by
    rw [map_sub,eq y l D hy hl,eq (s z y) (r z l) Z (by rw [ses.right,hy])
      (by rw [ses.left,hl,s.central_sweep Q hz]), inv, sub_self])

end Short

/-- First cohomology vanishes. -/
def Clear : Prop :=
  ∀ b : Q → A, (∀ g h, b (g*h) = b g + r g (b h)) →
    ∃ a : A, ∀ g : Q, b g = r g a - a

omit [Finite G] in
lemma Clear.prod {r : Dance G A} {s : Dance G B} {Q : Subgroup G}
    (h : r.Clear Q) (j : s.Clear Q) : (r.prod s).Clear Q := by
  intro b hb
  obtain ⟨x,hx⟩ := h (fun g ↦ (b g).1) (fun g k ↦ congrArg Prod.fst (hb g k))
  obtain ⟨y,hy⟩ := j (fun g ↦ (b g).2) (fun g k ↦ congrArg Prod.snd (hb g k))
  exact ⟨(x,y),fun g ↦ Prod.ext (hx g) (hy g)⟩

lemma clear_int : (trivial G ℤ).Clear Q := by
  let := Fintype.ofFinite Q
  intro b hb
  refine ⟨0, fun g ↦ ?_⟩
  have h : ∑ k, b (g*k) = ∑ k, b k := Equiv.sum_comp (Equiv.mulLeft g) b
  simp [hb,Finset.sum_add_distrib] at h
  simp [h]

omit [Finite G] in
lemma Short.lift_fixed {r : Dance G A} {s : Dance G B} {t : Dance G C}
    {i : A →+ B} {p : B →+ C} (ses : Short r s t i p)
    {Q : Subgroup G} (h : r.Clear Q) {c : C} (hc : c ∈ t.fixed Q) :
    ∃ b ∈ s.fixed Q, p b = c := by
  obtain ⟨b,e⟩ := ses.surj c
  choose u hu using (fun g : Q ↦ (ses.exact (s g b-b)).mp
    (by rw [map_sub,ses.right,e,hc _ g.2,sub_self]))
  obtain ⟨a,f⟩ := h u (fun g k ↦ ses.inj (by
    rw [hu,map_add,ses.left,hu,hu,map_sub,Q.coe_mul,s.mul]
    exact (add_comm .. |>.trans (sub_add_sub_cancel ..)).symm))
  refine ⟨b-i a, fun g hg ↦ ?_, by rw [map_sub,ses.vanish,e,sub_zero]⟩
  have t := hu ⟨g,hg⟩
  rw [f,map_sub,ses.left] at t
  rw [map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mpr t.symm)
