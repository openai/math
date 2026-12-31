module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.SquareBox
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bow
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings

/-!
# Printing and slotting yearbooks

Once the station has a Printing, imprints give usage by an arbitrary
PlainPage, and currency agreement at any marked PlainPage. Similarly a
crossing between three booklets; most importantly an almanac gives
entries on every plain page.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply Pillar
open scoped Ac Topology
open Slots Epic.Crate Register

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {X : Type*} {Y : Type*} {Z : Type*}
variable {U : UFrame I} {book : Books h.gears}

variable {s : Station I} {A B C : I → Tokens} {m : I → Marker}
variable {D : Deck s.U} {c : I → Vacuum.RateCard}
variable {e : U.Epoch}

/-- Page with marking (no width bound). -/
structure PaidPage (s : Station I) (A : I → Tokens) (m : I → Marker) : Prop
    extends PlainPage s A where
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots

theorem PaidPage.ord [PrintingKit] {x} (z : OrdMark s x A m) :
    PaidPage s A m :=
  ⟨PrintingKit.ord z, z.marked⟩

theorem PaidPage.wild_ord [PrintingKit] {x} (z : OrdMark s.wild x A m) :
    PaidPage s A m := by
  obtain ⟨⟨a, b, c, d⟩, f⟩ := PaidPage.ord z
  exact ⟨⟨a, b, c, d⟩, f⟩

theorem pay_slots_restrict (T : Tokens) (S : Finset ℕ) :
    (T.onSlots S).pay.slots = T.pay.slots ∩ S := by
  rw [Tokens.pay_slots, Tokens.pay_slots]
  ext x
  simp only [Finset.mem_image, Tokens.mem_onSlots, Finset.mem_inter]
  constructor
  · rintro ⟨t, ⟨a, b⟩, rfl⟩; exact ⟨⟨_, a, rfl⟩, b⟩
  · rintro ⟨⟨t, a, rfl⟩, b⟩; exact ⟨_, ⟨a, b⟩, rfl⟩

theorem PlainPage.onSlots (z : PlainPage s A) (S : Finset ℕ) :
    PlainPage (s.onSlots S) (words A S) where
  valid := z.valid.mono fun _ hi => (Slots.subset _ _).trans hi
  fits := z.fits.mono fun _ hi => Slots.fits hi _
  plain := z.plain.mono fun _ hi _ ht => hi _ (Slots.subset _ _ ht)
  supports := z.supports.mono fun i hi => by
    rw [words, Slots.width]
    exact Slots.supports hi _
  slots := z.slots.mono fun i hi => by
    change _ = (s.F.onSlots S).slots
    rw [words, pay_slots_restrict, Face.slots_onSlots, hi]

theorem PaidPage.onSlots (z : PaidPage s A m) (S : Finset ℕ) :
    PaidPage (s.onSlots S) (words A S) (markers m S) :=
  ⟨z.toPlainPage.onSlots S, z.marked.mono fun i hi => ⟨Slots.mark hi.1 _, by
    change (m i).slots ∩ _ = (s.F.onSlots S).slots
    rw [Face.slots_onSlots, hi.2]⟩⟩

namespace Printing

theorem onSlots (w : Printing s D c book) (S : Finset ℕ) :
    Printing (s.onSlots S) D c book :=
  ⟨w.valid, w.kit, w.sorted, w.scale, w.written⟩

theorem merges (w : Printing s D c book) (z : PlainPage s C)
    (cat : ∀ᶠ i in s.U.f, CatWords (A i) (B i) (C i))
    (ha : D.epoch.Frozen (fun i => (A i).pay))
    (hb : D.epoch.Frozen (fun i => (B i).pay)) :
    Merges book D.epoch A B C := by
  have k : ∀ᶠ i in s.U.f, CatWords (A i).pay (B i).pay (C i).pay ∧
      ArrowEq ((M.book i).mul (A i) (B i) (C i))
        ((book i).mul (A i).pay (B i).pay (C i).pay) := by
    filter_upwards [cat, z.valid, z.plain, w.kit, w.written] with i c v p kit hi
    rw [kit] at v
    exact ⟨c.pay, hi.book_mul c v p⟩
  filter_upwards [cat, D.epoch.eventually_iff.mp k, ha, hb] with t ct kt pa pb
  unfold ReadsMul
  filter_upwards [kt, pa, pb] with i hi ai bi
  obtain ⟨⟨_, e⟩, hi⟩ := hi
  have eq : (C i).pay = (C t).pay := by rw [← e, ai, bi, ct.pay.2]
  rwa [ai, bi, eq] at hi

variable [PrintingKit]

theorem page (w : Printing s D c book) (z : PlainPage s A) :
    ∀ᶠ t in s.U.f, payOK s.F (D.tray t) (A t).pay :=
  ((PrintingKit.claims w).page z).mono fun _ => And.left

theorem reads (w : Printing s D c book) (z : PlainPage s A) :
    ∀ᶠ t in s.U.f, Reads book (D.epoch.inn t) A (A t).pay :=
  ((PrintingKit.claims w).page z).mono fun _ => And.right

theorem frozen (w : Printing s D c book) (z : PlainPage s A) :
    D.epoch.Frozen (fun i => (A i).pay) :=
  (w.reads z).mono fun _ => Reads.paid

set_option linter.unusedSectionVars false in -- preserve API
theorem paid (w : Printing s D c book) (z : PaidPage s A m) :
    ∀ᶠ i in s.U.f, (c i).unit (A i).pay = s.unit m i := by
  exact w.citedRate z.toPlainPage z.marked

end Printing

variable {W : ℝ} {l : Booklet h book X}

namespace Booklet.Imprint

variable [PrintingKit]

theorem uses (k : l.Imprint s D c W) (w : Printing s D c book) (z : PlainPage s A) :
    l.Uses D.epoch W A where
  pos := k.pos
  read := w.reads z
  fiscal := (k.alignment.and (w.page z)).mono fun _ a => (a.1 _ a.2).1
  print := (k.alignment.and (w.page z)).mono fun _ a => (a.1 _ a.2).2.1
  width := (k.alignment.and (w.page z)).mono fun _ a =>
    (a.1 _ a.2).2.2.mono fun _ => And.left
  deep _ hd := ((k.deep _ hd).and (w.page z)).mono fun _ a => a.1 _ a.2

theorem coin_rate (k : l.Imprint s D c W) (w : Printing s D c book) (z : PlainPage s A) :
    ∀ᶠ i in s.U.f, (l.coin s.U A).unit i =
      W⁻¹ * ((h i).width * (c i).unit (A i).pay) := by
  apply D.epoch.eventually_iff.mpr
  filter_upwards [k.alignment, w.page z, w.frozen z] with t align ok paid
  filter_upwards [(align _ ok).2.2, paid] with i wi p
  change (l.page (A i).pay i).stall.width * (l.page (A i).pay i).stall.unit = _
  rw [p, ← wi.1, wi.2, mul_comm _ W, mul_assoc, inv_mul_cancel_left₀ k.pos.ne']

theorem coin_mark (k : l.Imprint s D c W) (w : Printing s D c book) (z : PaidPage s A m) :
    ∀ᶠ i in s.U.f, (l.coin s.U A).unit i = W⁻¹ * (h.cash s m).unit i := by
  filter_upwards [k.coin_rate w z.toPlainPage, w.paid z] with i hi pi
  rw [hi, pi, Holders.cash_unit]

theorem affordable (k : l.Imprint s D c W) (w : Printing s D c book)
    (z : PaidPage s A m) : Affordable (l.coin s.U A) (h.cash s m) :=
  ⟨_, inv_pos.mpr k.pos, (k.coin_mark w z).mono fun _ => le_of_eq⟩

end Booklet.Imprint

theorem Sync.box {g : Mirror.Gear} {L L' R R' T T' : g.N}
    {P : g.c.Cut L} {P' : g.c.Cut L'} {Q : g.c.Cut R} {Q' : g.c.Cut R'}
    {f : Mor (L ⊗ₒ R) T} {f' : Mor (L' ⊗ₒ R') T'}
    (x : Sync g.c.Cut P P') (y : Sync g.c.Cut Q Q') (w : ArrowEq f f') :
    Sync g.c.Cut (g.c.map f (g.g.rect P Q)) (g.c.map f' (g.g.rect P' Q')) := by
  cases x; cases y
  obtain rfl := w.tgt
  rw [w.eq]
  exact .refl

section Mix

variable {l' : Booklet h book Y} {n : Booklet h book Z}
variable {a : X → ℝ} {b : Y → ℝ} {d : Z → ℝ}
variable {P : Receipt h A} {Q : Receipt h B} {T : Receipt h C}

set_option backward.isDefEq.respectTransparency.types false in
theorem Cross.light {R} (k : Cross e l l' n R A B C)
    (u : l.Uses e W A) (v : l'.Uses e W B) (w : n.Uses e W C)
    (x : l.Charges e A a P) (y : l'.Charges e B b Q) (z : n.Charges e C d T)
    (le : ∀ i j t, R i j t → d t ≤ a i + b j) :
    (n.coin U C).Light (enclose C P Q) T := by
  have inner : ∀ᶠ t in U.f,
      Tendsto (fun i => gap (enclose C P Q i) (T i) / (n.coin U C).unit i)
        (e.inn t).f (𝓝 0) := by
    filter_upwards [x.full, y.full, z.full, u.fiscal, v.fiscal, w.fiscal,
      w.room z.small, w.coin, k.merges, k.blend] with t xt yt zt ut vt wt room coin merge blend
    obtain ⟨_, hx, xs⟩ := xt
    obtain ⟨_, hy, ys⟩ := yt
    obtain ⟨_, hz, zs⟩ := zt
    obtain ⟨_, fu⟩ := ut
    obtain ⟨_, fv⟩ := vt
    obtain ⟨_, fw⟩ := wt
    obtain ⟨_, hb⟩ := blend
    refine Tendsto.congr' ?_ (fw.spans hz (hb.pays fu fv fw x.small.nonneg
      y.small.nonneg room le hx.pay hy.pay))
    filter_upwards [xs, ys, zs, coin, merge] with i xi yi zi ci mi
    rw [ci]
    exact congrArg (· / _) ((Sync.box (g := h.gears i) xi yi mi).gap zi).symm
  exact fun _ hs => e.eventually_iff.mpr (inner.mono fun _ ht => ht hs)

theorem Merges.product (k : Merges book e A B C)
    (w : n.Uses e W C) {L : Z → X} {R : Z → Y}
    (sq : ∀ᶠ t in U.f, (l.reg e A t).Square (l'.reg e B t) (n.reg e C t)
      (book.mul (A t).pay (B t).pay (C t).pay) L R)
    (x : l.Charges e A a P) (y : l'.Charges e B b Q) :
    n.Charges e C (combined L R a b) (enclose C P Q) := by
  refine ⟨x.small.combined y.small L R, ?_⟩
  obtain ⟨_, hx, x'⟩ := x.small.bound
  obtain ⟨_, hy, y'⟩ := y.small.bound
  filter_upwards [x.full, y.full, k, sq, w.deep _ (add_nonneg hx hy)] with t xt yt merge sqt deep
  obtain ⟨_, fx, xs⟩ := xt
  obtain ⟨_, fy, ys⟩ := yt
  refine ⟨_, sqt.boxed ⟨x.small.nonneg, y.small.nonneg, _, _, hx, hy, deep, x', y'⟩ fx fy, ?_⟩
  filter_upwards [xs, ys, merge] with i xi yi mi
  exact Sync.box (g := h.gears i) xi yi mi

end Mix

namespace Almanac

variable {v : Almanac h book X Y Z}

theorem Entry.swap (k : v.Entry e A) : v.swap.Entry e A where
  west := k.east
  east := k.west
  joint := k.joint
  product {a b} _ _ x y := by
    have eq : combined v.swap.l v.swap.r a b = combined v.l v.r b a :=
      funext fun _ => add_comm ..
    rw [eq, Holders.pair_comm]
    exact k.product y x

theorem Loaded.swap {c d f} (k : v.Loaded e A c d f) :
    v.swap.Loaded e A c f d :=
  ⟨k.toEntry.swap, k.total, k.right, k.left⟩

theorem Gross.swap {e : s.U.Epoch} (k : v.Gross s e) : v.swap.Gross s e :=
  ⟨fun z => (k.usage z).swap⟩

namespace Print
variable [PrintingKit] (k : v.Print s D c)
include k

theorem entry (z : PlainPage s A) : v.Entry D.epoch A := by
  have x := z.onSlots v.S
  have y := z.onSlots v.T
  have p := k.press.onSlots v.S
  have q := k.press.onSlots v.T
  have w := k.joint.uses k.press z
  refine ⟨k.west.uses p x, k.east.uses q y, w, ?_⟩
  have cat : ∀ᶠ i in s.U.f, CatWords (words A v.S i) (words A v.T i) (A i) :=
    z.fits.mono fun _ hi => ⟨Slots.disjoint _ k.slots.disjoint, k.slots.union hi⟩
  have merge := k.press.merges z cat (p.frozen x) (q.frozen y)
  intro a b P Q px qy
  refine merge.product w ?_ px qy
  filter_upwards [k.square, cat, p.page x, q.page y, k.press.page z]
    with t sq cat' x' y' z' using sq _ _ _ x' y' z' cat'.pay

theorem atMark (z : PaidPage s A m) : v.AtMark s D.epoch A m :=
  ⟨k.entry z.toPlainPage,
   k.joint.affordable k.press z,
   k.west.affordable (k.press.onSlots _) (z.onSlots _),
   k.east.affordable (k.press.onSlots _) (z.onSlots _)⟩

theorem gross : v.Gross s D.epoch :=
  ⟨fun z => k.atMark (PaidPage.wild_ord z)⟩

end Print
end Almanac

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
