module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Salvo
public import OAI.NumberTheory.RankCircuits.XL.Seed.Measure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "G" => Deck K
local notation "k" => ZMod p

namespace Salvo
variable (s : Salvo K S p) (T : Finset Nat.Primes)

def pages := (stack p T).comp (s.old.print 1)

lemma pages_sync : s.old.motion.Sync (zoned p T) (s.pages T) := by
  intro g x
  rw [pages,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    (s.old.short _).left,stack_sync]

abbrev Book := zone p T ⧸ (s.pages T).range

def flip := (zoned p T).quotient (s.pages_sync T).stable_range

def fold : zone (K := K) (S := S) p T →+ s.Book T := QuotientAddGroup.mk' _

lemma fold_sync : (zoned p T).Sync (s.flip T) (s.fold T) := (zoned p T).sync_quot _

def shelf : s.old.Registry 1 →+ s.Book T :=
  QuotientAddGroup.map _ _ (stack p T) (by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩)

lemma shelf_eq (x) :
    s.shelf T (s.old.record 1 x) = s.fold T (stack p T x) := rfl

def leaf : s.Book T →+ Tagline K p T :=
  QuotientAddGroup.lift _ (coat p T) (by rintro _ ⟨x,rfl⟩; exact coat_stack ..)

lemma fold_surj : Surjective (s.fold T) := QuotientAddGroup.mk'_surjective _

lemma fold_zero (x) :
    s.fold T x = 0 ↔ ∃ y, s.pages T y = x :=
  QuotientAddGroup.eq_zero_iff _

lemma leaf_eq (x) : s.leaf T (s.fold T x) = coat p T x := rfl

lemma shelf_short (dis : Disjoint T S) :
    Short (s.old.turn 1) (s.flip T) (tagline p T) (s.shelf T) (s.leaf T) where
  left g x := by
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    rw [← (s.old.short _).right,shelf_eq,shelf_eq,stack_sync,s.fold_sync]
  right g x := by
    obtain ⟨x,rfl⟩ := s.fold_surj T x
    rw [← s.fold_sync,leaf_eq,leaf_eq,(zone_short p T dis).right]
  inj := (injective_iff_map_eq_zero _).mpr (by
    intro x hx
    obtain ⟨x,rfl⟩ := (s.old.short _).surj x
    rw [shelf_eq,fold_zero] at hx
    obtain ⟨y,hy⟩ := hx
    exact (s.old.short 1 |>.exact _).mpr ⟨y,stack_inj p T hy⟩)
  surj x := by
    obtain ⟨x,rfl⟩ := (zone_short (K := K) p T dis).surj x
    exact ⟨s.fold T x,rfl⟩
  exact x := by
    constructor
    · obtain ⟨x,rfl⟩ := s.fold_surj T x
      rw [leaf_eq,(zone_short p T dis).exact]
      rintro ⟨y,rfl⟩; exact ⟨s.old.record 1 y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := (s.old.short _).surj y
      exact coat_stack p T y

def skip : s.Book T →+ s.new.Registry 1 :=
  QuotientAddGroup.lift _ ((s.new.record 1).comp (zone p T).subtype)
    (by rintro _ ⟨x,rfl⟩; exact s.pay_p x)

lemma skip_eq (x) : s.skip T (s.fold T x) = s.new.record 1 x.val := rfl

lemma skip_sync : (s.flip T).Sync (s.new.turn 1) (s.skip T) := by
  intro g x
  obtain ⟨x,rfl⟩ := s.fold_surj T x
  rw [← s.fold_sync, skip_eq, skip_eq, ← (s.new.short _).right]
  rfl

lemma skip_pair : Pairing p (s.skip T) ((s.shelf T).comp s.reduce) :=
  ⟨by
    intro x; obtain ⟨x,rfl⟩ := s.fold_surj T x
    rw [← map_nsmul]
    rfl, by
    intro x; obtain ⟨x,rfl⟩ := (s.new.short _).surj x
    rw [← map_nsmul]
    rfl⟩

abbrev Circle := (s.skip T).ker

abbrev Void := s.new.Registry 1 ⧸ (s.skip T).range

abbrev twirl := (s.skip_sync T).ker

abbrev fade := (s.skip_sync T).cok

def Sign (x : Token K) (y : s.Circle T) :=
  ∃ h : x ∈ s.new.U, ∃ t,
    s.fold T t = y.val ∧ s.new.print 1 (⟨x,h⟩,0) = t.val

lemma sign_make (x : Token K) (h : x ∈ s.new.U)
    (val : ∀ v : V K, v.p ∉ T → v.p ∉ S → (divAdd x v : k) = 0) :
    ∃ y, s.Sign T x y := by
  let z := s.new.print 1 (⟨x,h⟩,0)
  have t : z ∈ zone p T := by
    intro v hv
    by_cases hs : v.p ∈ S
    · rw [z.1.2 v ((mem_over ..).mpr hs),Int.cast_zero]
    · change ((s.new.ink _).val v : k) = 0
      rw [s.new.ink_val]
      exact val v hv hs
  exact ⟨⟨s.fold T ⟨_,t⟩,(s.new.short 1).vanish _⟩,h,⟨_,t⟩,rfl,rfl⟩

variable {s T}

lemma Sign.sub {x x' : Token K} {y y' : s.Circle T}
    (h : s.Sign T x y) (h' : s.Sign T x' y') :
    s.Sign T (x-x') (y-y') := by
  obtain ⟨hx,t,eq,val⟩ := h
  obtain ⟨hx',t',eq',val'⟩ := h'
  let d := sub_mem hx hx'
  have i : ((⟨_,d⟩,0) : s.new.U × ℤ) = (⟨_,hx⟩,0) - (⟨_,hx'⟩,0) := rfl
  have e := (congrArg (s.new.print 1) i).trans (map_sub ..)
  exact ⟨d,t-t',(map_sub _ _ _).trans (congrArg₂ (· - ·) eq eq'),
    e.trans (congrArg₂ (· - ·) val val')⟩

lemma Sign.act {x : Token K} {y : s.Circle T} (h : s.Sign T x y) (g : G) :
    s.Sign T (tokens g x) (s.twirl T g y) := by
  obtain ⟨hx,t,eq,val⟩ := h
  let a := s.new.action g ⟨x,hx⟩
  have e : s.new.print 1 (a,0) = _ := (s.new.short _).left g (⟨x,hx⟩,0)
  exact ⟨a.2,zoned p T g t,(s.fold_sync T g t).trans (congrArg _ eq),
    e.trans (congrArg (cardboard g) val)⟩

lemma Sign.zero {x : Token K} {y : s.Circle T} (h : s.Sign T x y) :
    y = 0 ↔ ∃ z ∈ s.old.U, x = (p:ℕ) • z := by
  obtain ⟨hx,t,eq,val⟩ := h
  rw [Subtype.ext_iff,← eq, show (0 : s.Circle T).val = 0 from rfl,fold_zero]
  let x0 : s.old.U × ℤ := (⟨x,s.puff.le hx⟩,0)
  simp only [Subtype.ext_iff,← val]
  change (∃ a, (p:ℕ) • s.old.print 1 a = s.old.print 1 x0) ↔ _
  simp only [← map_nsmul,(s.old.short 1).inj.eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,a.1.2,congrArg (fun z ↦ z.1.val) ha.symm⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨(⟨_,hz⟩,0), Prod.ext (Subtype.ext he.symm) (show (p:ℕ) • (0:ℤ) = 0 from smul_zero _)⟩

variable (s T)

def rub : s.new.Registry 1 →+ s.Void T := QuotientAddGroup.mk' _

lemma rub_zone {x : Cardboard K S} (hx : x ∈ zone p T) :
    s.rub T (s.new.record 1 x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨s.fold T ⟨x,hx⟩,rfl⟩

lemma rub_bind (w) : s.rub T (s.new.bind 1 w) = 0 :=
  s.rub_zone T (x := (0,w)) (fun _ _ ↦ Int.cast_zero)

def erase : Track K S →+ s.Void T :=
  (s.rub T).comp (s.new.file 1)

lemma erase_sync : tracks.Sync (s.fade T) (s.erase T) := fun g J ↦ by
  rw [erase,AddMonoidHom.comp_apply,s.new.file_sync]
  rfl

lemma erase_onto : Surjective (s.erase T) := by
  intro a
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨⟨J,w⟩,rfl⟩ := (s.new.short _).surj a
  refine ⟨J,?_⟩
  change s.rub T _ = s.rub T _
  rw [← s.new.join,map_add,rub_bind]
  exact (add_zero (s.rub T (s.new.file 1 J))).symm

lemma erase_ink (x) : s.erase T (s.new.ink x) = 0 := by
  have e := congrArg (s.rub T) (s.new.ink_join 1 (x,0))
  rw [map_add,rub_bind,map_zero] at e
  exact (add_zero _).symm.trans e
