module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Invoice

/-!
# Sailing under a marker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


structure Hit (T : Tray) (F : Face) (s : ℕ) (x : Badge) (X : Badges) : Prop
    extends (T.shelf F).Unary s X where
  mem : x ∈ X
  slot : x.slot = s
  fast : ∀ b ∈ X, b ≠ x → T.lags b x

/-- Permitted addition under x (possibly empty). -/
structure Below (T : Tray) (x : Badge) (Y : Badges) : Prop where
  valid : Y ⊆ T.badges
  slot : ∀ b ∈ Y, b.slot = x.slot
  lag : ∀ b ∈ Y, T.lags b x

/-- Principal word with a marked token. -/
structure Balloon (T : Tray) (F : Face) (s : ℕ) (t : Token) (R : ℝ) (X : Tokens) : Prop where
  valid : X ⊆ T.kit.tokens
  plain : X.Plain
  face : X.pay.face ⊆ F
  hit : Hit T F s t.pay X.pay
  bound : UpTo R X.pay

/-- Bill under a specific balloon. -/
structure Stow (T : Tray) (s : ℕ) (t : Token) (X A : Tokens) : Prop
    extends Bill T s A where
  disj : Disjoint X A
  lag : ∀ u ∈ A, T.kit.score u < T.kit.score t

variable {T : Tray} {F : Face} {s : ℕ} {x : Badge} {X A B : Tokens} {Y Z : Badges}
variable {t : Token} {R : ℝ}

lemma Hit.unit (h : Hit T F s x Y) {r : RateCard} (o : r.Sorted T) : r.unit Y = r.rate x := by
  rw [RateCard.unit,h.slots,prod_singleton]
  exact o.top h.sub h.mem h.slot (fun _ m _ => h.fast _ m)

lemma Hit.add (h : Hit T F s x Y) (b : Below T x Z) : Hit T F s x (Y ∪ Z) := by
  refine ⟨⟨union_subset h.sub b.valid,h.active,?_⟩, mem_union_left _ h.mem,h.slot,
    forall_mem_union.mpr ⟨h.fast,fun _ m _ => b.lag _ m⟩⟩
  rw [slots_union,h.slots]
  exact union_eq_left.mpr (image_subset_iff.mpr fun _ m =>
    mem_singleton.mpr ((b.slot _ m).trans h.slot))

lemma Hit.lags (h : Hit T F s x Y) (b : Below T x Z) : (T.shelf F).Lags Z Y :=
  fun _ m => ⟨_,h.mem,b.slot _ m,b.lag _ m⟩

namespace Balloon

lemma active (b : Balloon T F s t R X) : s ∈ F.slots := b.hit.active

lemma slot (b : Balloon T F s t R X) : t.slot = s := b.hit.slot

lemma base (b : Balloon T F s t R X) : T.base X = X.pay := b.plain.base _

lemma dust (b : Balloon T F s t R X) (A) : T.dust (X ∪ A) = T.dust A := by
  rw [Tray.dust_union,b.plain.dust,empty_union]

lemma face_page (b : Balloon T F s t R X) (c : Calendar T F) {p} (hp : p ∈ T) :
    X.pay.face ⊆ page p s := by
  intro x h
  have d : x.1 ∈ X.pay.face.slots := mem_image_of_mem _ h
  rw [slots_face,b.hit.slots,mem_singleton] at d
  exact Face.onSlots_singleton.mpr ⟨c.covers hp (b.face h),d⟩

end Balloon

namespace Stow
lemma union (a : Stow T s t X A) (b : Stow T s t X B) (d : Disjoint A B) :
    Stow T s t X (A ∪ B) :=
  ⟨a.toBill.union b.toBill d, disjoint_union_right.mpr ⟨a.disj,b.disj⟩,
    forall_mem_union.mpr ⟨a.lag,b.lag⟩⟩

lemma sub (a : Stow T s t X A) (k : B ⊆ A) (b : Blank B) : Stow T s t X B :=
  ⟨a.toBill.sub k b,a.disj.mono_right k,fun _ m => a.lag _ (k m)⟩

lemma sdiff (a : Stow T s t X A) (k : B ⊆ A) (b : Blank B) : Stow T s t X (A \ B) :=
  a.sub sdiff_subset (a.toBlank.sdiff b k)

lemma empty (T s t X) : Stow T s t X ∅ :=
  ⟨⟨blank_empty,empty_subset _,by simp⟩,disjoint_empty_right _,by simp⟩

variable (a : Stow T s t X A) (b : Balloon T F s t R X) (c : Calendar T F)
include a b c

lemma below : Below T t.pay (T.base A) := by
  refine ⟨c.names.base_sub a.valid,?_,?_⟩
  · intro _ m
    obtain ⟨_,h,k⟩ := mem_biUnion.mp m
    exact (Token.base_slot (c.names.listed (a.valid h)).2 k).2.trans
      ((a.slot _ h).trans b.hit.slot.symm)
  · intro _ m
    obtain ⟨_,h,k⟩ := mem_biUnion.mp m
    obtain ⟨_,_,rfl⟩ := Token.base_core k
    exact Tray.lags_core (a.lag _ h)

lemma hit : Hit T F s t.pay (T.base (X ∪ A)) := by
  rw [Tray.base_union,b.base]
  exact b.hit.add (a.below b c)

lemma dust (y : Y ∈ T.dust A) : Below T t.pay Y := by
  have d := a.below b c
  have e := dust_lags (F:=F) y
  refine ⟨mem_powerset.mp (c.names.dust_sub a.valid y),?_,?_⟩
  · intro _ m
    obtain ⟨_,k,w,_⟩ := e _ m
    exact w.trans (d.slot _ k)
  · intro _ m
    obtain ⟨_,k,_,w⟩ := e _ m
    exact Tray.lags_iff.mpr ((Tray.lags_iff.mp w).trans (Tray.lags_iff.mp (d.lag _ k)))

end Stow

/-- Adding one peel to already-paid blanks. -/
structure Rise (T : Tray) (F : Face) (s : ℕ) (p : Ticket) (t : Token)
    (R : ℝ) (X A B : Tokens) : Prop where
  balloon : Balloon T F s t R X
  old : Stow T s t X A
  pay : Stow T s t X B
  cap : Cap T s p A
  peel : Peel T s p B
  disj : Disjoint A B

namespace Rise
variable {p : Ticket} (k : Rise T F s p t R X A B) (c : Calendar T F)
include k

lemma active : s ∈ F.slots := k.balloon.active

lemma invoice : Invoice T s p B := ⟨k.pay.toBill,k.peel⟩

lemma dis : Disjoint (X ∪ A) B :=
  disjoint_union_left.mpr ⟨k.pay.disj,k.disj⟩

lemma sub : X ∪ A ⊆ T.kit.tokens := union_subset k.balloon.valid k.old.valid

include c

lemma ticket : p ∈ T := k.invoice.ticket c

lemma capped : Capped T s p A := ⟨k.old.toBill,k.cap,k.ticket c⟩

lemma hit : Hit T F s t.pay (T.base (X ∪ A)) := k.old.hit k.balloon c

lemma face : (T.base (X ∪ A)).face ⊆ page p s := by
  rw [Tray.base_union,face_union,k.balloon.base]
  exact union_subset (k.balloon.face_page c (k.ticket c)) ((k.capped c).face c)

lemma width : UpTo ((sheet p s).room R) (T.base (X ∪ A)) := by
  rw [Tray.base_union]
  exact UpTo.union (by rw [k.balloon.base]; exact k.balloon.bound)
    ((k.capped c).width c) (T.base_disjoint k.old.disj)

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
