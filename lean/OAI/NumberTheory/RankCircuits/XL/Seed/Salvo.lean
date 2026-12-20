module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Registry
public import OAI.NumberTheory.RankCircuits.XL.Seed.Puff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "G" => Deck K
local notation "k" => ZMod p

structure Salvo (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (p : Nat.Primes) where
  old : Breath K S
  new : Breath K S
  puff : Puff old new p
  radius : ℝ
  pos : 0 < radius
  thin : old.Thin radius
  avoid (q) (hq : q ∈ S) (x : North.QL q) (pow : x^(p:ℕ) = 1) (near : ‖x-1‖ ≤ radius) : x = 1

lemma salvo (K : Type) [Field K] [NumberField K] (hp : p ∈ S) :
    Nonempty (Salvo K S p) := by
  obtain ⟨r,pr,h⟩ := hush S p.2.pos
  obtain ⟨u,v,thin,⟨e⟩⟩ := puff_exists K hp pr
  exact ⟨⟨u,v,e,r,pr,thin,h⟩⟩

namespace Salvo
variable (s : Salvo K S p)

def reduce : s.new.Registry 1 →+ s.old.Registry 1 :=
  QuotientAddGroup.map _ _ (.id _) (by
    rintro _ ⟨⟨x,i⟩,rfl⟩
    exact ⟨(⟨_,s.puff.le x.2⟩,i),rfl⟩)

lemma paid_zero (x : s.old.U) (n : ℤ) :
    s.new.record 1 (s.old.print 1 (x,n)) = 0 ↔ s.puff.π x = 0 := by
  rw [(s.new.short _).exact,s.puff.test]
  refine ⟨?_, fun h ↦ ⟨(⟨_,h⟩,n),rfl⟩⟩
  rintro ⟨⟨y,i⟩,eq⟩
  have he : ((⟨_,s.puff.le y.2⟩ : s.old.U),i) = (x,n) := (s.old.short 1).inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact y.2

def winds := s.puff.π.comp (AddMonoidHom.fst s.old.U ℤ)

lemma winds_surj : Surjective s.winds := by
  intro y
  obtain ⟨x,rfl⟩ := s.puff.surj y
  exact ⟨(x,0),rfl⟩

def paid : (Arch K → k) →+ s.new.Registry 1 :=
  s.winds.liftOfSurjective s.winds_surj
    ⟨(s.new.record 1).comp (s.old.print 1),fun _ h ↦ (s.paid_zero _ _).mpr h⟩

lemma paid_eq (x : s.old.U × ℤ) :
    s.paid (s.winds x) = s.new.record 1 (s.old.print 1 x) := by simp [paid]

lemma paid_short :
    Short (rails.row k) (s.new.turn 1) (s.old.turn 1) s.paid s.reduce where
  left g x := by
    obtain ⟨x,rfl⟩ := s.winds_surj x
    have u : s.old.motion.Sync (rails.row k) s.winds := fun g x ↦ s.puff.sync g x.1
    rw [← u,paid_eq,paid_eq,(s.old.short _).left,(s.new.short _).right]
  right g x := by
    obtain ⟨x,rfl⟩ := (s.new.short _).surj x
    rfl
  inj := (injective_iff_map_eq_zero _).mpr (by
    intro x hx
    obtain ⟨x,rfl⟩ := s.winds_surj x
    rw [paid_eq] at hx
    exact (s.paid_zero _ _).mp hx)
  surj x := by
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    exact ⟨s.new.record 1 x,rfl⟩
  exact x := by
    refine ⟨?_,?_⟩
    · obtain ⟨x,rfl⟩ := (s.new.short _).surj x
      change s.old.record 1 x = 0 → _
      rw [(s.old.short _).exact]
      rintro ⟨y,rfl⟩; exact ⟨_,s.paid_eq y⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := s.winds_surj y
      rw [paid_eq]; exact (s.old.short 1).vanish _

lemma pay_p (x : s.old.U × ℤ) :
    s.new.record 1 ((p:ℕ) • s.old.print 1 x) = 0 := by
  rw [map_nsmul,← paid_eq,← map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul,map_zero]

end Salvo

abbrev PatchPoint (K : Type) [Field K] [NumberField K] (T : Finset Nat.Primes) :=
  ↥(over K T)

def patches (T : Finset Nat.Primes) : Move G (PatchPoint K T) where
  act g v := ⟨ports g v.val,by simpa only [mem_over,ports_p] using v.2⟩
  one _ := Subtype.ext (ports.one _)
  mul _ _ _ := Subtype.ext (ports.mul ..)

abbrev Tagline (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (T : Finset Nat.Primes) :=
  (PatchPoint K T → ZMod p) × (Rim K → ZMod p)

def tagline (p : Nat.Primes) (T : Finset Nat.Primes) :
    Dance G (Tagline K p T) :=
  ((patches T).row (ZMod p)).prod (rims.row _)

def zone (p : Nat.Primes) (T : Finset Nat.Primes) :
    AddSubgroup (Cardboard K S) where
  carrier := {x | ∀ v, v.p ∉ T → (x.1.val v : ZMod p) = 0}
  zero_mem' _ _ := Int.cast_zero
  add_mem' {x y} hx hy v hv := by
    change ((x.1.val v + y.1.val v : ℤ) : ZMod p) = 0
    rw [Int.cast_add,hx v hv,hy v hv,add_zero]
  neg_mem' {x} hx v hv := by
    change ((-x.1.val v : ℤ) : ZMod p) = 0
    rw [Int.cast_neg,hx v hv,neg_zero]

lemma zone_stable (p : Nat.Primes) (T : Finset Nat.Primes) :
    (cardboard (K := K) (S := S)).Stable (zone p T) := by
  intro g x hx v hv
  change ((tracks g x.1).val v : ZMod p) = 0
  rw [tracks_apply]; exact hx _ (by simpa)

abbrev zoned (p : Nat.Primes) (T : Finset Nat.Primes) :=
  (cardboard (K := K) (S := S)).sub (zone_stable p T)

def coat (p : Nat.Primes) (T : Finset Nat.Primes) :
    zone (K := K) (S := S) p T →+ Tagline K p T where
  toFun x := (fun v ↦ x.val.1.val v.val,fun a ↦ x.val.2 a)
  map_zero' := Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
  map_add' _ _ := Prod.ext (funext fun _ ↦ Int.cast_add ..) (funext fun _ ↦ Int.cast_add ..)

def stack (p : Nat.Primes) (T : Finset Nat.Primes) :
    Cardboard K S →+ zone (K := K) (S := S) p T :=
  ((p:ℕ) • AddMonoidHom.id _).codRestrict _ fun x v _ ↦ by
    change ((((p:ℕ) • x.1.val) v : ℤ) : ZMod p) = 0
    simp

lemma stack_sync (p : Nat.Primes) (T : Finset Nat.Primes) :
    (cardboard (K := K) (S := S)).Sync (zoned p T) (stack p T) :=
  fun g x ↦ Subtype.ext (map_nsmul (cardboard g) p x).symm

lemma stack_inj (p : Nat.Primes) (T : Finset Nat.Primes) :
    Injective (stack (K := K) (S := S) p T) :=
  fun _ _ e ↦ smul_right_injective _ p.2.ne_zero (congrArg Subtype.val e)

lemma coat_stack (p : Nat.Primes) (T : Finset Nat.Primes) (x : Cardboard K S) :
    coat p T (stack p T x) = 0 := by
  refine Prod.ext (funext fun v ↦ ?_) (funext fun a ↦ ?_)
  · change ((((p:ℕ) • x.1.val) v.val : ℤ) : ZMod p) = 0
    simp
  · change (((p:ℕ) • x.2 a : ℤ) : ZMod p) = 0
    simp

lemma zone_short (p : Nat.Primes) (T : Finset Nat.Primes) (dis : Disjoint T S) :
    Short (cardboard (K := K)) (zoned p T) (tagline p T)
      (stack (S := S) p T) (coat p T) where
  left := stack_sync p T
  right g x := Prod.ext
    (funext fun v ↦ congrArg (fun i : ℤ ↦ (i : ZMod p)) (tracks_apply g x.val.1 v.val)) rfl
  inj := stack_inj p T
  surj z := by
    let J : D K := Finsupp.onFinset (over K T)
      (fun v ↦ if h : v ∈ over K T then (z.1 ⟨v,h⟩).cast else 0)
      (by intro v; split <;> simp_all only [ne_eq,not_true_eq_false,imp_true_iff])
    have gone (v : V K) (h : v.p ∉ T) : J v = 0 :=
      dite_eq_right (mt (mem_over ..).mp h)
    have away : Away (over K S) J := fun v hv ↦ gone v
      (Finset.disjoint_right.mp dis ((mem_over ..).mp hv))
    refine ⟨⟨(⟨J,away⟩,fun a ↦ (z.2 a).cast),fun v h ↦ ?_⟩,
      Prod.ext (funext fun v ↦ ?_) (funext fun a ↦ ZMod.intCast_zmod_cast _)⟩
    · exact show (J v : ZMod p) = _ from by rw [gone v h,Int.cast_zero]
    · change (J v.val : ZMod p) = z.1 v
      rw [show J v.val = (z.1 v).cast from dite_eq_left v.2,ZMod.intCast_zmod_cast]
  exact x := by
    refine ⟨fun hx ↦ ?_,by rintro ⟨_,rfl⟩; exact coat_stack ..⟩
    let J := x.val.1
    let m : ℤ := (p:ℕ)
    have div (y : ℤ) (h : (y : ZMod p) = 0) : (p:ℕ) • (y / m) = y := by
      rw [nsmul_eq_mul]
      exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
    let I := Finsupp.mapRange (· / m) (by simp) J.val
    have away : Away (over K S) I := fun v hv ↦ by
      rw [Finsupp.mapRange_apply,J.2 v hv]; simp
    refine ⟨(⟨I,away⟩,fun a ↦ x.val.2 a / m),Subtype.ext (Prod.ext ?_ (funext fun a ↦
      div _ (congrFun (congrArg Prod.snd hx) a)))⟩
    refine Subtype.ext (Finsupp.ext fun v ↦ div _ ?_)
    by_cases h : v.p ∈ T
    · exact congrFun (congrArg Prod.fst hx) ⟨_,(mem_over ..).mpr h⟩
    exact x.2 v h
