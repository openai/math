module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseWidths
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Ribbon.Segments
import OAI.NumberTheory.Langlands.Cube.LayerEff

/-!
# Inheriting test widths row by row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

abbrev Row (p : Sheet M.N Idle) (i) := (p.box i).idx
abbrev atom (p : Sheet M.N Idle) (i) := (p.box i).term
abbrev chips (p : Sheet M.N Idle) (i) (j : Row p i) := word (atom p i j)

/-- The clean word in a row is obtained by extending a word in the previous
sheet; the added width is prescribed by the fee. -/
structure Added {N : Ac.{0}} (x y : Atom N Grade) (dy : Qty) : Prop where
  clean : deg (word y) = y.g
  width : (word y).width = (word x).width + dy
  sub : word x ⊆ word y

structure Spread (S : Stock M) (p q : Sheet M.N Idle) (f : Entry I Idle) : Prop where
  tag : q.tag = p.tag + f
  fee : Approaches S.U S.F f.year f.width
  nn : 0 ≤ f.width
  cost : weight M q.box =ᶠ[S.U.f] weight M p.box
  add : ∀ᶠ i in S.U.f, ∀ j, ∃ k, Added (atom p i k) (atom q i j) (f.year i)

/-- Each word fits in some row of the larger sheet. -/
def Below (S : Stock M) (p q : Sheet M.N Idle) :=
  ∀ᶠ i in S.U.f, ∀ j, ∃ k, chips p i j ⊆ chips q i k

variable {p q r : Sheet M.N Idle} {f : Entry I Idle}

lemma Below.use (h : Below S q r) : ∀ᶠ i in S.U.f, q.box.use i ⊆ r.box.use i := by
  filter_upwards [h] with i g
  refine q.box.use_subset i fun j => ?_
  obtain ⟨k,h⟩ := g j
  exact h.trans (r.box.subset_use i k)

namespace Spread

variable (h : Spread S p q f)
include h

lemma wideL (a : WideL S.s p) (b : Allowed S.U S.s.K S.F q.box.use) :
    WideL S.s q where
  approaches := by rw [h.tag]; exact a.approaches.add h.fee
  allowed := b
  term := by
    filter_upwards [h.add,a.term,h.fee.le] with i g l le j
    obtain ⟨k,u⟩ := g j
    refine ⟨u.clean,?_⟩
    change _ ≤ (chips q i j).width ∧ (chips q i j).width ≤ _
    rw [h.tag,chips,u.width,Entry.width_add,Entry.year_add,Pi.add_apply]
    have v : f.width + f.width - f.year i ≤ f.year i :=
      sub_le_iff_le_add.mpr (add_le_add le le)
    exact ⟨le_trans (le_of_eq (by abel)) (add_le_add (l k).2.1 v),
      add_le_add (l k).2.2 le_rfl⟩

lemma wide (a : Wide S.s p) (b : Allowed S.U S.s.K S.F q.box.use) :
    Wide S.s q where
  approaches := by rw [h.tag]; exact a.approaches.add h.fee
  allowed := b
  term := by
    filter_upwards [h.add,a.term,h.fee.le] with i g l le j
    obtain ⟨k,u⟩ := g j
    refine ⟨u.clean,?_⟩
    change _ ≤ (chips q i j).width ∧ (chips q i j).width ≤ _
    rw [h.tag,chips,u.width]
    exact ⟨add_le_add (l k).2.1 le,add_le_add (l k).2.2 le_rfl⟩

lemma nonneg (a : YearNN S.U p.box) : YearNN S.U q.box := by
  filter_upwards [h.add,a,h.fee.le] with i g l le j
  obtain ⟨k,u⟩ := g j
  exact (add_nonneg (l k) (h.nn.trans le)).trans_eq u.width.symm

lemma le : p.tag.width ≤ q.tag.width := by
  rw [h.tag,Entry.width_add]
  exact le_add_of_nonneg_right h.nn

lemma badge {m} (a : PIT.Badge S.s p.box m) (b : PIT.Badge S.s r.box m) (c : Below S q r) :
    PIT.Badge S.s q.box m := by
  filter_upwards [a,b,c,h.add] with i l u g f
  refine ⟨fun j => ?_,l.2⟩
  obtain ⟨k,v⟩ := f j
  obtain ⟨z,w⟩ := g j
  exact (u.1 z).mono w ((l.1 k).subset.trans v.sub)

theorem glint {m} (a : GlintL S.s m p) (b : GlintL S.s m r) (c : Below S q r) :
    GlintL S.s m q := by
  have w := h.wideL a.toWideL (b.allowed.mono c.use)
  refine ⟨⟨w, b.regular.mono c.use,h.badge a.badge b.badge c,?_⟩,
    ⟨w.approaches.supports,a.white.nonneg.trans h.le,?_⟩,h.nonneg a.nn⟩
  · obtain ⟨z,m⟩ := a.mass
    refine ⟨z,?_⟩
    filter_upwards [m,h.cost] with i u e
    simpa only [e]
  · intro r u
    obtain ⟨k,g⟩ := a.white.positive r u
    exact ⟨k,g.trans_le (h.le _)⟩

lemma bound (a : ∃ z, ∀ᶠ i in S.U.f, weight M p.box i ≤ z) :
    ∃ z, ∀ᶠ i in S.U.f, weight M q.box i ≤ z := by
  obtain ⟨z,k⟩ := a
  refine ⟨z,?_⟩
  filter_upwards [k,h.cost] with i u e using e.le.trans u

theorem okL (a : S.OKL p) (b : S.Holds q.box.use) : S.OKL q :=
  ⟨⟨h.wideL a.toWideL b.used.toAllowed,b.used,h.bound a.bound⟩,b.policy⟩

theorem ok (a : S.OK p) (b : S.Holds q.box.use) : S.OK q :=
  ⟨⟨h.wide a.toWide b.used.toAllowed,b.used,h.bound a.bound⟩,b.policy⟩

end Spread

/-- Extend a word. -/
lemma added_of {N : Ac.{0}} {x y : Atom N Grade}
    (a : deg (word x) = x.g) {B : Tokens} (b : y.g = x.g + deg B)
    (d : Disjoint (word x) B) {v} (w : B.width = v) :
    Added x y v ∧ word y = word x ∪ B := by
  have g : deg (word x ∪ B) = y.g := by rw [deg_union d,a,b]
  exact ⟨⟨by rw [word_of g,g],by rw [word_of g,Tokens.width_union d,w],
    by rw [word_of g];exact Finset.subset_union_left⟩,word_of g⟩

lemma added_between {N : Ac.{0}} {x y z : Atom N Grade} {B C : Tokens}
    (a : deg (word x) = x.g) (b : y.g = x.g + deg B)
    (ain : deg (word z) = z.g) (bin : z.g = x.g + deg C)
    (h : B ⊆ C) {v} (w : B.width = v) :
    Added x y v ∧ word y ⊆ word z := by
  have f : deg (word x) + deg C = deg (word z) := by rw [a,ain,bin]
  have c := deg_cat f
  obtain ⟨m,u⟩ := added_of a b (c.disj.mono_right h) w
  refine ⟨m,?_⟩
  rw [u,← c.eq]
  exact Finset.union_subset_union (Finset.Subset.refl _) h

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Convexity along a cuboid
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

namespace Thread

variable {r : Thread M n} {x t : Spot n} (a : r.Approved S t)

abbrev bill (r : Thread M n) (x : Spot n) := r.fee (∑ j, x j)

lemma pref_tag (u : Sheet M.N Idle) :
    (u * r.point x).tag = (u * r.point 0).tag + r.bill x := by
  change u.tag + (r.base.tag + r.bill x) = (u.tag + (r.base.tag + r.bill 0)) + _
  rw [show r.bill 0 = 0 by simp [bill],add_zero,add_assoc]

lemma pref_grade (u : Sheet M.N Idle) (i j k) :
    (Ribbon.atom (u * r.point x) i (j,k)).g =
      (Ribbon.atom (u * r.point 0) i (j,k)).g + r.gain x i k := by
  change (Ribbon.atom u i j).g + ((r.atom i k).g + r.gain x i k) =
    (_ + ((r.atom i k).g + deg (r.payload 0 i k))) + _
  rw [payload_zero,deg_empty,add_zero,add_assoc]

include a

/-- The chosen segments can be appended to that row's word. -/
def Free (r : Thread M n) (S : Stock M) (t : Spot n) :=
  ∀ᶠ i in S.U.f, ∀ k, Disjoint (word (r.atom i k)) (r.payload t i k)

omit a in
lemma free_of (f : apartFrom S.s r.base.box.use r.rail.all) : r.Free S t :=
  f.mono fun i d k => d.mono (r.base.box.subset_use i k) (r.payload_all _ _ _)

open scoped Ac in
lemma Approved.cost :
    weight M (r.point x).box =ᶠ[S.U.f] weight M r.base.box := by
  filter_upwards [a.license.sound] with i u
  refine Finset.sum_congr rfl fun k _ => ?_
  change (M.bench i).rank (_ ⊗ₒ (r.rack i).ped) = _
  rw [Bench.rank_tensor,u.rank,mul_one]

lemma Approved.pref_cost (u : Sheet M.N Idle) :
    weight M (u * r.point x).box =ᶠ[S.U.f] weight M (u * r.point 0).box := by
  filter_upwards [a.cost (x := x),a.cost (x := 0)] with i ex eo
  rw [Sheet.mul_box,weight_mul,Sheet.mul_box,weight_mul,ex,eo]

lemma Approved.bill_nn (x0 : 0 ≤ x) : 0 ≤ (r.bill x).width := by
  have h : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => x0 j
  have y : (r.fee 0).width = 0 := by rw [map_zero];rfl
  exact y.ge.trans (a.mono h)

theorem Approved.between (x0 : 0 ≤ x) (xt : x ≤ t) (u : Sheet M.N Idle)
    (b : (u * r.point 0).box.Clean S.U) (c : (u * r.point t).box.Clean S.U) :
    Spread S (u * r.point 0) (u * r.point x) (r.bill x) ∧
    Below S (u * r.point x) (u * r.point t) := by
  have h : ∀ᶠ i in S.U.f, ∀ j k,
      Added (Ribbon.atom (u * r.point 0) i (j,k)) (Ribbon.atom (u * r.point x) i (j,k))
        ((r.bill x).year i) ∧
      chips (u * r.point x) i (j,k) ⊆ chips (u * r.point t) i (j,k) := by
    filter_upwards [b,c,a.width x0 xt] with i l m w
    intro j k
    exact added_between (l (j,k)) (pref_grade (x := x) (r := r) u i j k)
      (m (j,k)) (pref_grade (x := t) (r := r) u i j k)
      (payload_mono r i k xt) (w k)
  exact ⟨⟨pref_tag u,a.fee _,a.bill_nn x0,a.pref_cost u,
      h.mono fun _ f ⟨j,k⟩ => ⟨(j,k),(f j k).1⟩⟩,
    h.mono fun _ f ⟨j,k⟩ => ⟨(j,k),(f j k).2⟩⟩

theorem Approved.glint (x0 : 0 ≤ x) (xt : x ≤ t) {u : Sheet M.N Idle} {m}
    (b : GlintL S.s m (u * r.point 0)) (c : GlintL S.s m (u * r.point t)) :
    GlintL S.s m (u * r.point x) :=
  let h := a.between x0 xt u b.clean c.clean
  h.1.glint b c h.2

/-- The sheet at every point is legit if the base is and inventory fits. -/
theorem Approved.onward (x0 : 0 ≤ x) (xt : x ≤ t)
    (b : r.base.box.Clean S.U) (f : r.Free S t) :
    Spread S r.base (r.point x) (r.bill x) ∧
    ∀ᶠ i in S.U.f, (r.point x).box.use i ⊆ r.base.box.use i ∪ r.rail.all i := by
  have h : ∀ᶠ i in S.U.f, ∀ j,
      Added (r.atom i j) (Ribbon.atom (r.point x) i j) ((r.bill x).year i) ∧
      chips (r.point x) i j = word (r.atom i j) ∪ r.payload x i j := by
    filter_upwards [b,f,a.width x0 xt] with i l d w j
    exact added_of (l j) rfl ((d j).mono_right (r.payload_mono i j xt)) (w j)
  refine ⟨⟨rfl,a.fee _,a.bill_nn x0,a.cost,h.mono fun _ g j => ⟨j,(g j).1⟩⟩,?_⟩
  filter_upwards [h] with i g
  refine Batch.use_subset _ i fun j => ?_
  change chips _ _ _ ⊆ _
  rw [(g j).2]
  exact Finset.union_subset_union (r.base.box.subset_use i j) (r.payload_all _ _ _)

variable (e : S.Ideal) (d : S.policy r.rail.all) (f : r.Free S t)
include e d f

theorem Approved.okL (x0 : 0 ≤ x) (xt : x ≤ t) (b : S.OKL r.base) :
    S.OKL (r.point x) :=
  let h := a.onward x0 xt b.clean f
  h.1.okL b ⟨(b.usage.union a.license.usage).mono h.2,e.mono (e.union b.policy d) h.2⟩

theorem Approved.boardL (b : S.OKL r.base) : S.bookL.Runs (r.board t) :=
  a.runsL fun s => by
    let x := (ends (fun j => (a.pos j).le)).obj s
    exact a.okL e d f x.2.1 x.2.2 b

theorem Approved.ok (x0 : 0 ≤ x) (xt : x ≤ t) (b : S.OK r.base) :
    S.OK (r.point x) :=
  let h := a.onward x0 xt b.clean f
  h.1.ok b ⟨(b.usage.union a.license.usage).mono h.2,e.mono (e.union b.policy d) h.2⟩

theorem Approved.board (b : S.OK r.base) : S.book.Runs (r.board t) :=
  a.runs fun s => by
    let x := (ends (fun j => (a.pos j).le)).obj s
    exact a.ok e d f x.2.1 x.2.2 b

end Thread

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Positivity of consecutive strings
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

section

variable [Serre.Available.{0}]

theorem of_strict {Y : Board M Idle n} (p : S.StrictPositive Y)
    (r : S.book.Runs Y) : S.Positive r.cube := by
  intro m u _ _ h mass g d
  rw [acyclic_tot_iff]
  have e : cellEdge (h.reading.diagram r.cube d) =
      fun _ _ v => S.reader.map _ _ (MX.wl u.box (Y.map v.le)) := by
    funext a b v; exact h.arrow (d a) (d b) (r.go v.le)
  rw [e]
  exact p mass g

namespace Thread

variable [FoilLaw] {r : Thread M n} {t : Spot n}

theorem Approved.marked (a : r.Approved S t) (b : S.Torch) :
    S.MarkedPositive (r.board t) := by
  apply Pattern.marked_of_squares a.pos a.comm b.bright
  · intro x y l d hd g
    change S.MarkedPositive (r.cube (corner _ _))
    rw [r.cube_corner_eq g]
    exact (a.cast l x.2.1 y.2.2 hd g).warm b
  · intro m u w x
    exact a.glint x.2.1 x.2.2 (w ⊥) (w ⊤)

theorem Approved.positive (a : r.Approved S t) (b : S.Torch)
    (l : S.book.Runs (r.board t)) : S.Positive l.cube :=
  of_strict (MarkedPositive.strict (a.marked b)) l

theorem Approved.positiveL (a : r.Approved S t) (b : S.Torch)
    (l : S.bookL.Runs (r.board t)) : S.PositiveL l.cube :=
  MarkedPositive.run (a.marked b) l

end Thread
end

section

variable {σ : Type} {d : σ → ℕ}

@[implicit_reducible]
def axis (A : Atlas M d) (θ : σ → ℚ →+ Entry I Idle) (a : σ) (p : Sheet M.N Idle)
    (b : ∀ i, Row p i → Fin (d a + 1) → ℕ) : Thread M (d a + 1) :=
  ⟨(A.axis a).toRail,θ a,p,b⟩

variable [Finite σ] {A : Atlas M d} {o : Entry I Idle} {θ : σ → ℚ →+ Entry I Idle}
  {s : Lab.Stencil σ S.F} {a : σ} {p : Sheet M.N Idle}
  {b : ∀ i, Row p i → Fin (d a + 1) → ℕ}

theorem approved (h : S.Prism s A o θ) (n : 0 ≤ s.dir a) {t : Spot (d a + 1)}
    (p0 : ∀ j, 0 < t j) (f : (axis A θ a p b).Fits S.U t) :
    (axis A θ a p b).Approved S t where
  license := (h.licit.axis a).toLicit
  fee := h.licit.fee a
  dir := by rw [h.stencil] at n; exact n
  pos := p0
  fits := f

lemma axis_subset (i) : (A.axis a).all i ⊆ A.whole i := by
  let := Fintype.ofFinite σ
  exact Finset.Subset.trans (show _ ⊆ (A.axis a).whole i from Finset.subset_union_left)
    (fun _ w => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,w⟩))

lemma budget (h : S.Prism s A o θ) (e : S.Ideal) :
    S.policy (axis A θ a p b).rail.all :=
  e.mono h.policy (.of_forall axis_subset)

lemma free (f : apartFrom S.s p.box.use A.whole) (t : Spot (d a + 1)) :
    (axis A θ a p b).Free S t :=
  Thread.free_of (f.mono fun i w => w.mono_right (axis_subset i))

end

lemma window (F : Face) (a : F) : 0 ≤ (F.window F).dir a :=
  fun i => (F.sun_rays a).nonneg i

/-- Offsets in e.g. the first half always work. -/
theorem fits {U : UFrame I} (r : Thread M n) (g : Tendsto r.k U.f atTop)
    (h : ∀ᶠ i in U.f, ∀ l j, r.start i l j ≤ span (r.k i) / 2)
    (t : Spot n) : r.Fits U t := by
  have small : ∀ᶠ k in atTop, ∀ j, 2 * count k (t j) ≤ span k := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨m,w⟩ := exists_nat_gt (t j)
    filter_upwards [eventually_ge_atTop (2*m)] with k a
    have u := count_mono k w.le
    have e : count k (m : ℚ) = m*k.factorial := by
      unfold count; rw [← Nat.cast_mul, Nat.floor_natCast]
    rw [e] at u
    apply le_trans (Nat.mul_le_mul_left _ u)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a
  filter_upwards [g.eventually small,h] with i f a l j
  specialize f j
  specialize a l j
  omega

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
