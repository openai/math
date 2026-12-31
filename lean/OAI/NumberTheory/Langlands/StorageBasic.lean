module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Stores and supports

We abstract the administration of *independent tensor positions* for spectators,
as needed especially in Paper IV (probes) and Paper V. A store consists of:

* a Boolean algebra of `Region`s, with a notion of `Tiny` (think: finite at each index);
* renamings (`Move`s), acting injectively on positions;
* axioms ensuring plentiful fresh positions and control of renamings.

Example: positions are pairs (color, serial number), with infinitely many positions
of each color; regions are sets of positions; moves are color-preserving injections.
More generally we use ultraproducts. All axioms are elementary; one can additionally
ask that each countable family of tiny regions is contained in a tiny region (class
`DirectedStore`).

A storage structure on a type is an action by renaming with tiny supports. Support
is defined by invariance, not by the choice of any concrete representative. Thus,
for example, any equivariant operation preserves supports. One can always shrink
a support to a tiny one.

Main lemmas:
* `Storage.exists_tiny`, `Storage.Supports.inf`, `Storage.Supports.shrink`
* `Store.Bank`, `Store.Bank.fresh`, `Store.Bank.sdiff`, `Store.Bank.split`
* `Storage.exists_apart`
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u v w

/-- An abstract supply of positions. -/
structure Store where
  /-- Type of regions -/
  Region : Type u
  /-- Regions form a Boolean algebra. -/
  [regionAlg : BooleanAlgebra Region]
  /-- Renamings -/
  Move : Type u
  /-- Multiplication is composition (second factor applied first). -/
  [moveMonoid : Monoid Move]
  /-- Regions moved covariantly. -/
  act : Move → Region → Region
  act_bot (m : Move) : act m ⊥ = ⊥
  act_sup (m : Move) (r s : Region) : act m (r ⊔ s) = act m r ⊔ act m s
  act_inf (m : Move) (r s : Region) : act m (r ⊓ s) = act m r ⊓ act m s
  act_injective (m : Move) : Function.Injective (act m)
  one_act (r : Region) : act 1 r = r
  mul_act (m n : Move) (r : Region) : act (m * n) r = act m (act n r)
  move_ext {m n : Move} : act m = act n → m = n
  /-- Tiny regions (think indexwise finite) -/
  Tiny : Region → Prop
  tiny_bot : Tiny ⊥
  tiny_mono {r s : Region} : r ≤ s → Tiny s → Tiny r
  tiny_sup {r s : Region} : Tiny r → Tiny s → Tiny (r ⊔ s)
  tiny_act (m : Move) {r : Region} : Tiny r → Tiny (act m r)
  /-- Two disjoint copies of the store. -/
  split : ∃ m n : Move, Disjoint (act m ⊤) (act n ⊤)
  /-- A copy minus a tiny region still contains a copy. -/
  fresh (m : Move) {r : Region} : Tiny r → ∃ n : Move, act n ⊤ ≤ act m ⊤ \ r
  /-- Glue moves with disjoint images on their respective pieces. -/
  glue' {r : Region} {m n : Move} (h : Disjoint (act m r) (act n rᶜ)) :
    ∃ k : Move, (∀ t ≤ r, act k t = act m t) ∧ (∀ t ≤ rᶜ, act k t = act n t)
  /-- On a tiny region extend the move by a permutation fixing positions outside
  the region and its image. -/
  extend' (m : Move) {r : Region} (ht : Tiny r) :
    ∃ k l : Move, k * l = 1 ∧ l * k = 1 ∧
      (∀ t ≤ r, act k t = act m t) ∧
      (∀ t ≤ (r ⊔ act m r)ᶜ, act k t = act 1 t)

attribute [instance] Store.regionAlg Store.moveMonoid

/-- Countable directedness of tiny supports (no countable joins required). -/
class DirectedStore (S : Store) : Prop where
  /-- Find a common tiny region. -/
  directed (r : ℕ → S.Region) : (∀ n, S.Tiny (r n)) →
    ∃ t, S.Tiny t ∧ ∀ n, r n ≤ t

namespace Store

variable (S : Store)

/-- The moves agree on a region. -/
def Agree (r : S.Region) (m n : S.Move) : Prop :=
  ∀ t ≤ r, S.act m t = S.act n t

/-- A bank contains a copy of the whole store. -/
def Bank (r : S.Region) : Prop := ∃ m, S.act m ⊤ ≤ r

attribute [simp] act_bot act_sup act_inf one_act mul_act

variable {r t b : S.Region} {m n k : S.Move}

theorem act_mono (m : S.Move) : Monotone (S.act m) := by
  intro r t h
  exact inf_eq_left.mp (by rw [← act_inf, inf_eq_left.mpr h])

theorem act_le (m : S.Move) (r : S.Region) : S.act m r ≤ S.act m ⊤ :=
  S.act_mono m le_top

theorem act_disjoint (m : S.Move) (h : Disjoint r t) : Disjoint (S.act m r) (S.act m t) := by
  rw [disjoint_iff, ← act_inf, disjoint_iff.mp h, act_bot]

theorem glue (h : Disjoint (S.act m r) (S.act n rᶜ)) : ∃ k, S.Agree r k m ∧ S.Agree rᶜ k n :=
  S.glue' h

theorem extend (m : S.Move) (ht : S.Tiny r) :
    ∃ k l : S.Move, k * l = 1 ∧ l * k = 1 ∧
      S.Agree r k m ∧ S.Agree (r ⊔ S.act m r)ᶜ k 1 :=
  S.extend' m ht

theorem bank_top : S.Bank ⊤ := ⟨1, le_top⟩

variable {S}

theorem Tiny.mono (ht : S.Tiny t) (h : r ≤ t) : S.Tiny r := S.tiny_mono h ht

theorem Tiny.sup (hr : S.Tiny r) (ht : S.Tiny t) : S.Tiny (r ⊔ t) :=
  S.tiny_sup hr ht

theorem Tiny.act (hr : S.Tiny r) (m : S.Move) : S.Tiny (S.act m r) := S.tiny_act m hr

theorem Agree.mono (h : S.Agree t m n) (hrt : r ≤ t) : S.Agree r m n :=
  fun i hi => h i (hi.trans hrt)

theorem Agree.refl : S.Agree r m m := fun _ _ => rfl
theorem Agree.symm (h : S.Agree r m n) : S.Agree r n m := fun _ hi => (h _ hi).symm

theorem Agree.trans (h : S.Agree r m n) (h' : S.Agree r n k) : S.Agree r m k :=
  fun _ hi => (h _ hi).trans (h' _ hi)

theorem Agree.sup (h : S.Agree r m n) (h' : S.Agree t m n) : S.Agree (r ⊔ t) m n := by
  intro i hi
  rw [← inf_eq_left.mpr hi, inf_sup_left, act_sup, act_sup, h _ inf_le_right, h' _ inf_le_right]

theorem Agree.mul_right (h : S.Agree (S.act k r) m n) : S.Agree r (m * k) (n * k) := by
  intro i hi
  rw [mul_act, mul_act, h _ (S.act_mono k hi)]

theorem Bank.mono (h : S.Bank r) (hrt : r ≤ t) : S.Bank t :=
  h.imp fun _ hm => hm.trans hrt

theorem Bank.act (h : S.Bank r) (m : S.Move) : S.Bank (S.act m r) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨m * n, ?_⟩
  rw [mul_act]
  exact S.act_mono m hn

theorem Bank.sdiff (h : S.Bank b) (hr : S.Tiny r) : S.Bank (b \ r) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := S.fresh m hr
  exact ⟨n, hn.trans (sdiff_le_sdiff hm le_rfl)⟩

theorem Bank.split (h : S.Bank b) :
    ∃ r t, S.Bank r ∧ S.Bank t ∧ r ≤ b ∧ t ≤ b ∧ Disjoint r t := by
  obtain ⟨m, n, hd⟩ := S.split
  obtain ⟨k, hk⟩ := h
  exact ⟨_, _, (S.bank_top.act m).act k, (S.bank_top.act n).act k,
    (S.act_le k _).trans hk, (S.act_le k _).trans hk, S.act_disjoint k hd⟩

/-- Fix a tiny region while moving the rest into a specified bank. -/
theorem Bank.fresh (h : S.Bank b) (hr : S.Tiny r) :
    ∃ m, S.Agree r m 1 ∧ S.act m ⊤ ≤ r ⊔ b ∧ S.act m rᶜ ≤ b := by
  obtain ⟨n, hn⟩ := h.sdiff hr
  have hn' := (S.act_le n rᶜ).trans hn
  have hd : Disjoint (S.act 1 r) (S.act n rᶜ) := by
    rw [one_act]
    exact (disjoint_sdiff_self_right).mono_right hn'
  obtain ⟨m, hm, hm'⟩ := S.glue hd
  have hmb : S.act m rᶜ ≤ b := (hm' _ le_rfl).trans_le (hn'.trans sdiff_le)
  refine ⟨m, hm, ?_, hmb⟩
  rw [← sup_compl_eq_top (x := r), act_sup, hm r le_rfl, one_act]
  exact sup_le_sup le_rfl hmb

/-- If m and n agree on r ∩ t, bridge by moves agreeing on t (respectively with
each other), while following m and n on r. -/
theorem Agree.bridge (h : S.Agree (r ⊓ t) m n) (hr : S.Tiny r) :
    ∃ j k, S.Agree r m j ∧ S.Agree t j k ∧ S.Agree r k n := by
  obtain ⟨p, hp⟩ := S.bank_top.sdiff ((hr.act m).sup (hr.act n))
  have hd : Disjoint (S.act m r ⊔ S.act n r) (S.act p rᶜ) :=
    disjoint_sdiff_self_right.mono_right ((S.act_le p _).trans hp)
  obtain ⟨j, hj, hj'⟩ := S.glue (hd.mono_left le_sup_left)
  obtain ⟨k, hk, hk'⟩ := S.glue (hd.mono_left le_sup_right)
  refine ⟨j, k, hj.symm, ?_, hk⟩
  have h₁ : S.Agree (r ⊓ t) j k :=
    (hj.mono inf_le_left).trans (h.trans (hk.symm.mono inf_le_left))
  have h₂ : S.Agree rᶜ j k := hj'.trans hk'.symm
  exact (h₁.sup h₂).mono (by
    rw [sup_comm, sup_inf_left, compl_sup_eq_top, top_inf_eq]; exact le_sup_right)

theorem apart (hr : S.Tiny r) (ht : S.Tiny t) (h : Disjoint r t) :
    ∃ m n, Disjoint (S.act m ⊤) (S.act n ⊤) ∧ S.Agree r m 1 ∧ S.Agree t n 1 := by
  obtain ⟨b, c, hb, hc, hb', hc', hd⟩ := (S.bank_top.sdiff (hr.sup ht)).split
  obtain ⟨m, hm, hm', -⟩ := hb.fresh hr
  obtain ⟨n, hn, hn', -⟩ := hc.fresh ht
  refine ⟨m, n, Disjoint.mono hm' hn' ?_, hm, hn⟩
  have hbt : Disjoint t b := disjoint_sdiff_self_right.mono le_sup_right hb'
  have hrc : Disjoint r c := disjoint_sdiff_self_right.mono le_sup_left hc'
  exact (h.sup_right hrc).sup_left (hbt.symm.sup_right hd)

end Store

/-- A storage structure: move acts, values have tiny supports. -/
structure Storage (S : Store.{u}) (α : Type v) where
  /-- Rename positions on a value. -/
  move : S.Move → α → α
  move_one (x : α) : move 1 x = x
  move_mul (m n : S.Move) (x : α) : move (m * n) x = move m (move n x)
  exists_tiny' (x : α) : ∃ r, S.Tiny r ∧ ∀ {m n}, S.Agree r m n → move m x = move n x

namespace Storage

variable {S : Store} {α : Type v} {β : Type w} (A : Storage S α) {x : α} {y : β}
variable {r t : S.Region} {m n : S.Move}

attribute [simp] move_one move_mul

/-- Invariant support: moving x depends only on where positions in r are sent. -/
def Supports (r : S.Region) (x : α) : Prop :=
  ∀ ⦃m n⦄, S.Agree r m n → A.move m x = A.move n x

theorem exists_tiny (x : α) : ∃ r, S.Tiny r ∧ A.Supports r x :=
  A.exists_tiny' x

theorem move_injective (m : S.Move) : Function.Injective (A.move m) := by
  intro x y h
  obtain ⟨r, hr, hx⟩ := A.exists_tiny x
  obtain ⟨t, ht, hy⟩ := A.exists_tiny y
  obtain ⟨k, l, -, hl, hk, -⟩ := S.extend m (hr.sup ht)
  rw [← hx (hk.mono le_sup_left), ← hy (hk.mono le_sup_right)] at h
  simpa only [← move_mul, hl, move_one] using congrArg (A.move l) h

variable {A} {B : Storage S β}

theorem Supports.mono (hx : A.Supports r x) (hrt : r ≤ t) : A.Supports t x :=
  fun _ _ h => hx (h.mono hrt)

theorem Supports.fix (hx : A.Supports r x) (h : S.Agree r m 1) : A.move m x = x :=
  (hx h).trans (A.move_one _)

theorem Supports.move (hx : A.Supports r x) (m : S.Move) :
    A.Supports (S.act m r) (A.move m x) := by
  intro j k h
  rw [← move_mul, ← move_mul]
  exact hx h.mul_right

theorem Supports.map (hx : A.Supports r x) (f : α → β)
    (hf : ∀ m, B.move m (f x) = f (A.move m x)) : B.Supports r (f x) := by
  intro m n h
  rw [hf, hf, hx h]

theorem Supports.inf_of_tiny (hx : A.Supports r x) (hy : A.Supports t x)
    (hr : S.Tiny r) : A.Supports (r ⊓ t) x := by
  intro m n h
  obtain ⟨j, k, hj, hjk, hk⟩ := h.bridge hr
  rw [hx hj, hy hjk, hx hk]

theorem Supports.shrink (hx : A.Supports r x) :
    ∃ t, S.Tiny t ∧ t ≤ r ∧ A.Supports t x := by
  obtain ⟨t, ht, hy⟩ := A.exists_tiny x
  exact ⟨_, ht.mono inf_le_left, inf_le_right, hy.inf_of_tiny hx ht⟩

theorem Supports.inf (hx : A.Supports r x) (hy : A.Supports t x) :
    A.Supports (r ⊓ t) x := by
  obtain ⟨s, hs, hsr, hz⟩ := hx.shrink
  exact (hz.inf_of_tiny hy hs).mono (inf_le_inf hsr le_rfl)

/-- If values supported disjointly, they are unchanged by suitable moves even with
disjoint whole images. -/
theorem exists_apart (hx : A.Supports r x) (hy : B.Supports t y) (h : Disjoint r t) :
    ∃ m n, Disjoint (S.act m ⊤) (S.act n ⊤) ∧ A.move m x = x ∧ B.move n y = y := by
  obtain ⟨r', hr, hr', hx'⟩ := hx.shrink
  obtain ⟨t', ht, ht', hy'⟩ := hy.shrink
  obtain ⟨m, n, hmn, hm, hn⟩ := Store.apart hr ht (h.mono hr' ht')
  exact ⟨m, n, hmn, hx'.fix hm, hy'.fix hn⟩

variable (A)

@[simp]
theorem supports_top (x : α) : A.Supports ⊤ x := by
  obtain ⟨_, _, h⟩ := A.exists_tiny x
  exact h.mono le_top

theorem supports_move (m : S.Move) (x : α) : A.Supports (S.act m ⊤) (A.move m x) :=
  (A.supports_top x).move m

end Storage

end OAI.NumberTheory.Langlands
