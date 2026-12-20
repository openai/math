module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Defect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function
open Dance

/-! Additive measurements on finite elementary modules. -/

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

structure Pale (p : Nat.Primes) (A : Type) [AddCommGroup A] : Prop where
  fin : Finite A
  kills : ∀ x : A, (p:ℕ) • x = 0

lemma Pale.inj (h : Pale p B) (mono : Injective i) : Pale p A :=
  have := h.fin
  ⟨Finite.of_injective _ mono,fun a ↦ mono (by rw [map_nsmul,map_zero,h.kills])⟩

lemma Pale.surj (h : Pale p A) (onto : Surjective i) : Pale p B :=
  have := h.fin
  ⟨Finite.of_surjective _ onto, fun b ↦ by obtain ⟨a,rfl⟩ := onto b; rw [← map_nsmul,h.kills,map_zero]⟩

lemma Pale.sub (h : Pale p A) (S : AddSubgroup A) : Pale p S := h.inj S.subtype_injective

structure Test (p : Nat.Primes) (G : Type) [Group G] where
  val : {A : Type} → [AddCommGroup A] → Dance G A → ℝ
  cost {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {r : Dance G A} {s : Dance G B} {t : Dance G C}
    {i : A →+ B} {j : B →+ C} : Pale p B → Short r s t i j → val s = val r + val t

namespace Dance.Sync
variable (u : r.Sync s i)

def ker (u : r.Sync s i) : Dance G i.ker := r.sub u.stable_ker
def cok (u : r.Sync s i) : Dance G (B ⧸ i.range) := s.quotient u.stable_range
def ran (u : r.Sync s i) : Dance G i.range := s.sub u.stable_range
lemma rest : r.Sync u.ran i.rangeRestrict := fun g a ↦ Subtype.ext (u g a)
lemma in_ran : u.ran.Sync s i.range.subtype := fun _ _ ↦ rfl
lemma in_ker : u.ker.Sync r i.ker.subtype := fun _ _ ↦ rfl
lemma out : s.Sync u.cok (QuotientAddGroup.mk' _) := fun _ _ ↦ rfl

end Dance.Sync

namespace Test
variable (T : Test p G)

lemma zero (r : Dance G A) [Subsingleton A] : T.val r = 0 := by
  have h : Short r r r 0 0 :=
    ⟨fun _ _ ↦ Subsingleton.elim ..,fun _ _ ↦ Subsingleton.elim ..,
      fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ ⟨0,Subsingleton.elim ..⟩,
      fun _ ↦ iff_of_true (Subsingleton.elim ..) ⟨0,Subsingleton.elim ..⟩⟩
  simpa using (T.cost ⟨inferInstance,fun _ ↦ Subsingleton.elim ..⟩ h).symm

lemma iso (u : r.Sync s i) (h : Pale p A) (bij : Bijective i) : T.val r = T.val s := by
  let r0 := r.sub (U := ⊥) (fun g _ (h : _ = 0) ↦ by rw [h,map_zero]; exact zero_mem _)
  have e : Short r0 r s (AddSubgroup.subtype _) i :=
    ⟨fun _ _ ↦ rfl,u,Subtype.val_injective,bij.surjective, fun a ↦ by
      rw [← i.map_zero,bij.injective.eq_iff]
      exact ⟨by rintro rfl; exact ⟨0,rfl⟩,by rintro ⟨a,rfl⟩; exact a.2⟩⟩
  simpa only [T.zero r0,zero_add] using T.cost h e

def index (u : r.Sync s i) := T.val u.ker - T.val u.cok

lemma index_iso (u : r.Sync s i) (bij : Bijective i) : T.index u = 0 := by
  have : Subsingleton i.ker :=
    ⟨fun x y ↦ Subtype.ext (bij.injective (x.2.trans y.2.symm))⟩
  have : Subsingleton (B ⧸ i.range) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact (QuotientAddGroup.eq_zero_iff _).mpr (bij.surjective b)
  rw [index,T.zero,T.zero,sub_self]

end Test
variable {f : A →+ B} {g : B →+ A}

def Pairing (p : Nat.Primes) (f : A →+ B) (g : B →+ A) :=
  (∀ x, g (f x) = (p:ℕ) • x) ∧ (∀ y, f (g y) = (p:ℕ) • y)

lemma Pairing.swap (h : Pairing p f g) : Pairing p g f := ⟨h.2,h.1⟩

lemma Pairing.pale [Finite A] [Finite B] (h : Pairing p f g) :
    Pale p f.ker ∧ Pale p (B ⧸ f.range) := by
  refine ⟨⟨inferInstance, fun x ↦ Subtype.ext ?_⟩,⟨inferInstance,fun y ↦ ?_⟩⟩
  · change _ • x.val = 0
    rw [← h.1,show f x.val = 0 from x.2,map_zero]
  · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,h.2 y⟩

def stampMul (p : Nat.Primes) (A : Type) [AddCommGroup A] :=
  (p:ℕ) • AddMonoidHom.id A

lemma stamp_apply (p : Nat.Primes) (x : A) :
    stampMul p A x = (p:ℕ) • x := AddMonoidHom.nsmul_apply ..

lemma Dance.stamp (r : Dance G A) (p : Nat.Primes) :
    r.Sync r (stampMul p A) :=
  fun _ _ ↦ by rw [stamp_apply,stamp_apply,map_nsmul]

namespace Test
variable (T : Test p G)


lemma compose [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) :
    T.index u + T.index v = T.index (r.stamp p) := by
  let m := stampMul p A
  have gf (x) : g (f x) = m x := (h.1 x).trans (stamp_apply ..).symm
  have w : r.Sync r m := r.stamp p
  have hp : Pairing p m (.id _) := ⟨stamp_apply p,stamp_apply p⟩
  let i : m.ker →+ g.ker := (f.comp m.ker.subtype).codRestrict _
    (fun x ↦ (gf x.val).trans x.2)
  let j : g.ker →+ B ⧸ f.range := (QuotientAddGroup.mk' _).comp g.ker.subtype
  let k : B ⧸ f.range →+ A ⧸ m.range := QuotientAddGroup.map _ _ g
    (by rintro _ ⟨x,rfl⟩; exact ⟨x,(gf x).symm⟩)
  have si : w.ker.Sync v.ker i := fun _ _ ↦ Subtype.ext (u ..)
  have sj : v.ker.Sync u.cok j := fun _ _ ↦ rfl
  have sk : u.cok.Sync w.cok k := fun σ x ↦ by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact congrArg (QuotientAddGroup.mk' _) (v σ y)
  have le : f.ker ≤ m.ker := fun x (hx : f x = 0) ↦ by
    rw [AddMonoidHom.mem_ker,← gf,hx,map_zero]
  have e1 : Short u.ker w.ker si.ran (AddSubgroup.inclusion le) i.rangeRestrict := by
    refine ⟨fun _ _ ↦ rfl,si.rest,?_,i.rangeRestrict_surjective,fun y ↦ ?_⟩
    · exact fun x y hxy ↦ Subtype.ext (congrArg m.ker.subtype hxy)
    · rw [Subtype.ext_iff,Subtype.ext_iff]
      change f y.val = 0 ↔ _
      exact ⟨fun hy ↦ ⟨⟨_,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.2⟩
  have e2 : Short si.ran v.ker sj.ran i.range.subtype j.rangeRestrict := by
    refine ⟨si.in_ran,sj.rest,Subtype.val_injective,j.rangeRestrict_surjective,fun y ↦ ?_⟩
    rw [Subtype.ext_iff]
    change (y.val : B ⧸ f.range) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨⟨y,⟨x,?_⟩,Subtype.ext hx⟩,rfl⟩
      rw [AddMonoidHom.mem_ker,← gf,hx]; exact y.2
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x.val,rfl⟩
  let q := QuotientAddGroup.mk' f.range
  have e3 : Short sj.ran u.cok sk.ran j.range.subtype k.rangeRestrict := by
    refine ⟨sj.in_ran,sk.rest,Subtype.val_injective,k.rangeRestrict_surjective,fun y ↦ ?_⟩
    rw [Subtype.ext_iff]
    constructor
    · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      change ((g y : A) : A ⧸ m.range) = 0 → _
      rw [QuotientAddGroup.eq_zero_iff]
      rintro ⟨x,hx⟩
      have d : y - f x ∈ g.ker := by rw [AddMonoidHom.mem_ker,map_sub,gf,hx,sub_self]
      refine ⟨⟨_,⟨_,d⟩,rfl⟩, ?_⟩
      have : q (f x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
      exact show q (y - f x) = q y from by rw [map_sub,this,sub_zero]
    · rintro ⟨⟨_,y,rfl⟩,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff (g y.val)).mpr
        (show g y.val ∈ m.range by rw [show g y.val = 0 from y.2]; exact zero_mem _)
  let l : A ⧸ m.range →+ A ⧸ g.range := QuotientAddGroup.map _ _ (.id _)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,gf x⟩)
  have e4 : Short sk.ran w.cok v.cok k.range.subtype l := by
    refine ⟨sk.in_ran,?_,Subtype.val_injective,?_,fun x ↦ ⟨?_,?_⟩⟩
    · intro σ x; obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x; rfl
    · intro x; obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x; exact ⟨x,rfl⟩
    · obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change (x : A ⧸ g.range) = 0 → _
      rw [QuotientAddGroup.eq_zero_iff]
      rintro ⟨y,rfl⟩
      exact ⟨⟨_, q y,rfl⟩,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact show (g x : A ⧸ g.range) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  change T.val u.ker - T.val u.cok + (T.val v.ker - T.val v.cok) =
    T.val w.ker - T.val w.cok
  rw [T.cost hp.pale.1 e1, T.cost h.swap.pale.1 e2, T.cost h.pale.2 e3, T.cost hp.pale.2 e4]
  abel

lemma stamp_zero [Finite A] (r : Dance G A) : T.index (r.stamp p) = 0 := by
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    let m := stampMul p A
    have w : r.Sync r m := r.stamp p
    by_cases e : Nat.card m.range < n
    · have h : Pairing p m.rangeRestrict m.range.subtype :=
        ⟨stamp_apply p,fun _ ↦ Subtype.ext (stamp_apply ..)⟩
      rw [← T.compose w.rest w.in_ran h,add_comm,T.compose w.in_ran w.rest h.swap]
      exact ih _ e _ rfl
    · have le : Nat.card A ≤ Nat.card m.range := hn.symm ▸ not_lt.mp e
      have surj := (m.range.subtype_injective.bijective_of_nat_card_le le).surjective
      have onto : Surjective m := fun x ↦ by obtain ⟨x,rfl⟩ := surj x; exact x.2
      exact T.index_iso w ((Finite.surjective_iff_bijective).mp onto)

lemma balance [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) : T.val u.ker + T.val v.ker = T.val u.cok + T.val v.cok := by
  rw [← sub_eq_zero,add_sub_add_comm]
  exact (T.compose u v h).trans (T.stamp_zero _)

end Test

def logSize (X : Type) : ℝ := Real.log (Nat.card X)

lemma card_ses (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    Nat.card B = Nat.card A * Nat.card C := by
  have ib : Bijective i.rangeRestrict :=
    ⟨fun _ _ h ↦ mono (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  have jb : Bijective j.range.subtype :=
    ⟨Subtype.val_injective,fun c ↦ ⟨⟨_,onto c⟩,rfl⟩⟩
  rw [← j.ker.card_mul_index,AddSubgroup.index_ker,
    show j.ker = i.range from SetLike.ext exact,Nat.card_congr (.ofBijective _ ib),
    Nat.card_congr (.ofBijective _ jb)]

lemma logSize_ses [Finite B] (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    logSize B = logSize A + logSize C := by
  have := Finite.of_injective _ mono
  have := Finite.of_surjective _ onto
  rw [logSize,card_ses mono onto exact,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

lemma logSize_sub_ses [Finite B] (e : Short r s t i j)
    {U : AddSubgroup A} {V : AddSubgroup B} {W : AddSubgroup C}
    (left : ∀ a, i a ∈ V ↔ a ∈ U)
    (right : ∀ b ∈ V, j b ∈ W) (lift : ∀ c ∈ W, ∃ b ∈ V, j b = c) :
    logSize V = logSize U + logSize W := by
  let k := (i.comp U.subtype).codRestrict V (fun u ↦ (left _).mpr u.2)
  let l := (j.comp V.subtype).codRestrict W (fun v ↦ right _ v.2)
  refine logSize_ses (i := k) (j := l)
    (fun _ _ h ↦ Subtype.ext (e.inj (congrArg V.subtype h))) ?_ ?_
  · intro c; obtain ⟨b,hb,eq⟩ := lift _ c.2
    exact ⟨⟨_,hb⟩,Subtype.ext eq⟩
  · intro b
    rw [Subtype.ext_iff]
    change j b.val = 0 ↔ _
    refine ⟨fun h ↦ ?_, by rintro ⟨_,rfl⟩; exact e.vanish _⟩
    obtain ⟨a,ha⟩ := (e.exact _).mp h
    exact ⟨⟨_,(left _).mp (ha.symm ▸ b.2)⟩,Subtype.ext ha⟩
