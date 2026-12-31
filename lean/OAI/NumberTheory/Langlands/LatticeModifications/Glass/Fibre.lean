module

public import OAI.NumberTheory.Langlands.LatticeModifications.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk

/-!
# Comparing washes through slots

In a family of slots, each ambient cut specializes at each slot. We use
these cuts on intervals and define links of intervals between slots.

Here and in the prolongation lemma, only one window at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

/-- A family of washes over the same target, with chosen sets of displayed arrows. -/
structure Glass (C D : Ac) [Abel C] [Measured C] [Abel D] [Measured D] (N J : Type) where
  v (X : N) : C
  atV (j : J) (X : N) : D
  w (j X) : Wash (v X) (atV j X)
  Dye {X Y} : ((j : J) → Mor (atV j X) (atV j Y)) → Prop

namespace Glass

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {N J : Type}
  (g : Glass C D N J)

/-- Interval with its washes. -/
structure Piece where
  X : N
  Y : C
  q : Sq (g.v X) Y
  out (j : J) : D
  chart (j : J) : Sq (g.atV j X) (out j)
  paints (j : J) : (g.w j X).Paints q (chart j)

@[reducible] def piece {X} {Y : C} (q : Sq (g.v X) Y) : g.Piece where
  X := X
  Y := Y
  q := q
  out j := (g.w j X).piece q
  chart j := (g.w j X).chart q
  paints j := (g.w j X).paints q

/-- Link: map on all ambient pieces inducing comparisons. -/
structure Link (i j : J) where
  edge (X) : Mor (g.atV i X) (g.atV j X)
  respects (X S) : (edge X).push (g.w i X S) ≤ g.w j X S
  comm {X Y} (f : ∀ j, Mor (g.atV j X) (g.atV j Y)) : g.Dye f →
    f i ≫ₐ edge Y = edge X ≫ₐ f j

namespace Link

variable {g} {i j k : J} (l : g.Link i j) (p : g.Piece)

theorem carries : (p.chart i).Carries (p.chart j) (l.edge p.X) where
  lo := by rw [← (p.paints i).lo, ← (p.paints j).lo]; exact l.respects ..
  hi := by rw [← (p.paints i).hi, ← (p.paints j).hi]; exact l.respects ..

def map : Mor (p.out i) (p.out j) := (l.carries p).map

theorem square : (p.chart i).Square (p.chart j) (l.edge p.X) (l.map p) :=
  (l.carries p).square

theorem natural {p s : g.Piece} {f : ∀ j, Mor (g.atV j p.X) (g.atV j s.X)}
    (hf : g.Dye f)
    (a : ∀ j, Mor (p.out j) (s.out j))
    (ha : ∀ j, (p.chart j).Square (s.chart j) (f j) (a j)) :
    a i ≫ₐ l.map s = l.map p ≫ₐ a j :=
  ((ha i).seq (l.square s)).unique (by
    rw [l.comm f hf]
    exact (l.square p).seq (ha j))

theorem map_seq (m : g.Link j k) (n : g.Link i k)
    (h : l.edge p.X ≫ₐ m.edge p.X = n.edge p.X) :
    l.map p ≫ₐ m.map p = n.map p :=
  ((l.square p).seq (m.square p)).unique (h.symm ▸ n.square p)

end Link

/-- Simultaneous generators of cuts by displayed endomorphisms. -/
def Generates : Prop :=
  ∀ (X) (S : Sb (g.v X)), ∃ f : ∀ j, Mor (g.atV j X) (g.atV j X),
    g.Dye f ∧ ∀ j, (f j).range = g.w j X S

namespace Link

variable {g} {i j k : J} (hg : g.Generates)
include hg

theorem push (l : g.Link i j) (X S) (e : (l.edge X).Epic) :
    (l.edge X).push (g.w i X S) = g.w j X S := by
  obtain ⟨f,h,q⟩ := hg X S
  rw [← q, ← Mor.range_seq, l.comm f h, Mor.range_seq, e.range, Mor.push_top, q]

theorem pull (l : g.Link i j) (m : g.Link j k) (X S)
    (e : ShortExactA (l.edge X) (m.edge X))
    (scale : (g.w j X).scale = (g.w i X).scale + (g.w k X).scale) :
    (l.edge X).pull (g.w j X S) = g.w i X S := by
  symm
  refine (len_faithful D).sb_eq (Mor.push_le_iff.mp (l.respects X S)) ?_
  rw [← (len D).sb_push_monic e.monic ((l.edge X).pull _), Mor.push_pull,
    ExactA.iff_range.mp e.exact]
  apply add_left_cancel (a := (len D).sb ((m.edge X).push (g.w j X S)))
  rw [(len D).sb_push_add, m.push hg X S e.epic]
  change rk (g.w k X S) + rk (g.w i X S) = rk (g.w j X S)
  rw [(g.w _ _).rk_apply, (g.w _ _).rk_apply, (g.w _ _).rk_apply, scale, add_mul, add_comm]

theorem shortExact (l : g.Link i j) (m : g.Link j k) (p : g.Piece)
    (e : ShortExactA (l.edge p.X) (m.edge p.X))
    (scale : (g.w j p.X).scale = (g.w i p.X).scale + (g.w k p.X).scale) :
    ShortExactA (l.map p) (m.map p) := by
  have ml := (l.square p).monic (by
    rw [← (p.paints _).lo, ← (p.paints _).lo, pull hg l m _ _ e scale])
  have ep := (m.square p).epic (by
    rw [← (p.paints _).hi, ← (p.paints _).hi, push hg m _ _ e.epic])
  refine ⟨ml, (len_faithful D).exact_of_rk_add ?_ ?_, ep⟩
  · apply ((l.square p).seq (m.square p)).unique
    rw [e.exact.seq_eq_zero]
    exact Sq.square_zero ..
  · have lenp t : len D (p.out t) = (g.w t p.X).scale * len C p.Y :=
      Wash.length (p.paints t).sub
    rw [(len D).rk_monic ml, (len D).rk_epic ep, lenp, lenp, lenp, scale, add_mul]

end Link

end Glass

end OAI.NumberTheory.Langlands.LatticeModifications

end
end

/-!
# Crossing washed intervals by prolongation

For slots at different centers one may have the right to cross slot cuts
only up to some width smaller than the one being used for the display.
Suppose further that one still has links out of a sufficiently thick slot
(extending through the whole display width). Then crossings are available
on any short-width subquotient read via the display width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {N J : Type}
  {g : Glass C D N J} {i j k t : J}

/-- Scalar determining a smaller width. -/
structure Clip (g : Glass C D N J) where
  base (X) : Mor (g.v X) (g.v X)
  atV (j X) : Mor (g.atV j X) (g.atV j X)
  commute {j X} (f : Mor (g.atV j X) (g.atV j X)) : f ≫ₐ atV j X = atV j X ≫ₐ f
  follows (j X) : (g.w j X).Follows (g.w j X) (base X) (atV j X)

def Clip.Narrow (τ : g.Clip) (p : g.Piece) : Prop :=
  (τ.base p.X).push p.q.hi ≤ p.q.lo

variable {τ : g.Clip} {p : g.Piece}

theorem Clip.narrow_at (h : τ.Narrow p) (j : J) :
    (τ.atV j p.X).push (p.chart j).hi ≤ (p.chart j).lo := by
  rw [← (p.paints j).hi, ← (p.paints j).lo]
  exact (τ.follows j p.X).inc h

/-- Comparison natural on narrow pieces. -/
structure Thread (τ : g.Clip) (i j : J) where
  map {p : g.Piece} : τ.Narrow p → Mor (p.out i) (p.out j)
  natural {p s : g.Piece} (hp : τ.Narrow p) (hs : τ.Narrow s)
    {f : ∀ j, Mor (g.atV j p.X) (g.atV j s.X)} (hf : g.Dye f)
    (a : ∀ j, Mor (p.out j) (s.out j))
    (ha : ∀ j, (p.chart j).Square (s.chart j) (f j) (a j)) :
    a i ≫ₐ map hs = map hp ≫ₐ a j

def Link.thread (l : g.Link i j) (τ : g.Clip) : Thread τ i j where
  map {p} _ := l.map p
  natural _ _ := l.natural

variable (g) in
def Cogenerates : Prop :=
  ∀ (X) (S : Sb (g.v X)), ∃ f : ∀ j, Mor (g.atV j X) (g.atV j X),
    g.Dye f ∧ ∀ j, (f j).ker = g.w j X S

/-- Prolong both slots and cross the indicated kernel modulo the short width. -/
structure NarrowCross (τ : g.Clip) (l : g.Link t i) (m : g.Link t j) : Prop where
  ambient (X) :
    (l.edge X).ker ⊓ (τ.atV t X).ker ≤ (m.edge X).ker
  epic (p : g.Piece) : (l.map p).Epic

namespace NarrowCross

variable (hg : g.Cogenerates) {l : g.Link t i} {m : g.Link t j}
include hg

theorem ker_le (h : NarrowCross τ l m) (hp : τ.Narrow p) :
    (l.map p).ker ≤ (m.map p).ker := by
  rw [← Mor.pull_bot, ← Mor.pull_bot, ← Mor.push_le_iff, (m.square p).push_le_iff,
    (l.square p).pull_pull, Sq.pull_bot, Sq.pull_bot, Mor.push_le_iff]
  obtain ⟨f,hf,a⟩ := hg p.X p.q.lo
  have e s : (f s).ker = (p.chart s).lo :=
    (a s).trans (p.paints s).lo
  rw [← e, ← e, ← Mor.ker_seq, ← Mor.ker_seq, ← l.comm f hf, ← m.comm f hf,
    Mor.ker_seq, Mor.ker_seq]
  apply le_trans _ ((f t).pull_mono (h.ambient _))
  rw [Mor.pull_inf]
  refine inf_le_inf le_rfl ?_
  rw [← Mor.ker_seq, τ.commute, Mor.ker_seq, e, ← Mor.push_le_iff]
  exact τ.narrow_at hp t

def desc (h : NarrowCross τ l m) (hp : τ.Narrow p) : Mor (p.out i) (p.out j) :=
  (h.epic p).desc _ (ker_le hg h hp)

theorem seq_desc (h : NarrowCross τ l m) (hp : τ.Narrow p) :
    l.map p ≫ₐ h.desc hg hp = m.map p :=
  (h.epic p).seq_desc ..

def thread (h : NarrowCross τ l m) : Thread τ i j where
  map := h.desc hg
  natural {p s} hp hs _ hf a ha := by
    apply (h.epic p).cancel.mp
    rw [← Mor.seq_assoc, ← l.natural hf a ha, Mor.seq_assoc, seq_desc,
      ← Mor.seq_assoc _ (h.desc hg hp), seq_desc, m.natural hf a ha]

/-- Two crossings compose if the extension legs agree with the outside arrow.
The resulting crossing triangle on narrow pieces is used for charges on cones. -/
theorem triangle {n : g.Link t k}
    (h : NarrowCross τ l m) (s : NarrowCross τ m n)
    (e : g.Link i k)
    (hp : τ.Narrow p)
    (he : l.edge p.X ≫ₐ e.edge p.X = n.edge p.X) :
    (h.thread hg).map hp ≫ₐ (s.thread hg).map hp = e.map p := by
  change h.desc hg hp ≫ₐ s.desc hg hp = _
  apply (h.epic p).cancel.mp
  rw [← Mor.seq_assoc, seq_desc, seq_desc]
  exact (l.map_seq p e n he).symm

end NarrowCross

end OAI.NumberTheory.Langlands.LatticeModifications.Glass

end
end

/-!
# Trimming the source interval

A span trick to use for naturality of slot crossing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {N J : Type}
  {g : Glass C D N J} {τ : g.Clip} {p s : g.Piece}

variable (p s) (f : Mor (g.v p.X) (g.v s.X))

@[reducible] def trim : g.Piece :=
  g.piece (Sq.interval (p.q.lo ⊓ f.pull s.q.lo) (p.q.hi ⊓ f.pull s.q.hi))

theorem trim_lo : (trim p s f).q.lo = p.q.lo ⊓ f.pull s.q.lo :=
  Sq.interval_lo (inf_le_inf p.q.lo_le_hi (f.pull_mono s.q.lo_le_hi))

theorem trim_hi : (trim p s f).q.hi = p.q.hi ⊓ f.pull s.q.hi :=
  Sq.interval_hi ..

theorem trim_left : (trim p s f).q.Carries p.q (aid (g.v p.X)) where
  lo := by rw [trim_lo, Mor.aid_push]; exact inf_le_left
  hi := by rw [trim_hi, Mor.aid_push]; exact inf_le_left

theorem trim_right : (trim p s f).q.Carries s.q f where
  lo := by rw [trim_lo, Mor.push_le_iff]; exact inf_le_right
  hi := by rw [trim_hi, Mor.push_le_iff]; exact inf_le_right

theorem trim_narrow (hp : τ.Narrow p) (hs : τ.Narrow s)
    (e : τ.base p.X ≫ₐ f = f ≫ₐ τ.base s.X) :
    τ.Narrow (trim p s f) := by
  rw [Clip.Narrow, trim_lo, trim_hi]
  refine le_inf (((τ.base _).push_mono inf_le_left).trans hp) ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, e, Mor.seq_push]
  exact ((τ.base _).push_mono (Mor.push_le_iff.mpr inf_le_right)).trans hs

variable {p s f}

/-- A raw display lifting f. -/
structure Color (τ : g.Clip) (p s : g.Piece) where
  arr : Mor (g.v p.X) (g.v s.X)
  atR (j) : Mor (g.atV j p.X) (g.atV j s.X)
  comm : τ.base p.X ≫ₐ arr = arr ≫ₐ τ.base s.X
  follows (j) : (g.w j p.X).Follows (g.w j s.X) arr (atR j)
  dye : g.Dye atR

namespace Color

variable (c : Color τ p s)

theorem carries (h : p.q.Carries s.q c.arr) (j) :
    (p.chart j).Carries (s.chart j) (c.atR j) :=
  (p.paints j).carries (s.paints j) (c.follows j) h

def map (h : p.q.Carries s.q c.arr) (j) : Mor (p.out j) (s.out j) :=
  (c.carries h j).map

theorem square (h : p.q.Carries s.q c.arr) (j) :
    (p.chart j).Square (s.chart j) (c.atR j) (c.map h j) :=
  (c.carries h j).square

theorem thread (h : p.q.Carries s.q c.arr)
    {i j} (t : Thread τ i j) (hp : τ.Narrow p) (hs : τ.Narrow s) :
    c.map h i ≫ₐ t.map hs = t.map hp ≫ₐ c.map h j :=
  t.natural hp hs c.dye _ (c.square h)

@[reducible] def left (w : g.Dye (fun j => aid (g.atV j p.X))) :
    Color τ (trim p s c.arr) p where
  arr := aid _
  atR _ := aid _
  comm := by simp
  follows _ := Wash.follows_aid _
  dye := w

@[reducible] def right : Color τ (trim p s c.arr) s :=
  { c with }

end Color
end OAI.NumberTheory.Langlands.LatticeModifications.Glass

end
end

/-!
# Assembling comparisons

A thread assigns maps to raw narrow pieces, natural for exact squares. We show
it gives maps on assembled narrow pieces, natural even for squares only seen
after assembly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  {N J : I → Type}
  {g : ∀ i, Glass (C i) (D i) (N i) (J i)}
  {τ : ∀ i, (g i).Clip} {b : Bulk U C} {d : Bulk U D}

abbrev PieceSeq (g : ∀ i, Glass (C i) (D i) (N i) (J i)) := ∀ i, (g i).Piece

def Bright (g : ∀ i, Glass (C i) (D i) (N i) (J i))
    (b : Bulk U C) (d : Bulk U D) (j : ∀ i, J i) : Prop :=
  ∀ X : ∀ i, N i, b.Rises d (fun i => ((g i).w (j i) (X i)).scale)

variable [Serre.Available.{0}]

namespace PieceSeq

variable (p : PieceSeq g)

@[reducible] def topBase (b : Bulk U C) : b.plan.cat :=
  b.obj fun i => (g i).v (p i).X

@[reducible] def base (b : Bulk U C) : b.plan.cat :=
  b.obj fun i => (p i).Y

@[reducible] def topView (d : Bulk U D) (j : ∀ i, J i) : d.plan.cat :=
  d.obj fun i => (g i).atV (j i) (p i).X

@[reducible] def view (d : Bulk U D) (j : ∀ i, J i) : d.plan.cat :=
  d.obj fun i => (p i).out (j i)

def home (b : Bulk U C) : Sq (p.topBase b) (p.base b) :=
  b.plan.sq _ _ fun i => (p i).q

def away (d : Bulk U D) (j : ∀ i, J i) :
    Sq (p.topView d j) (p.view d j) :=
  d.plan.sq _ _ fun i => (p i).chart (j i)

def Narrow (τ : ∀ i, (g i).Clip) : Prop := ∀ i, (τ i).Narrow (p i)

variable {j k : ∀ i, J i}

def edge (d : Bulk U D)
    (t : ∀ i, Thread (τ i) (j i) (k i))
    (h : p.Narrow τ) : Mor (p.view d j) (p.view d k) :=
  d.plan.map _ _ fun i => (t i).map (h i)

end PieceSeq

namespace Bright

variable {j : ∀ i, J i}

@[reducible] def rinse (w : Bright g b d j) (X : ∀ i, N i) : b.Rinse d where
  X := b.obj fun i => (g i).v (X i)
  Y := d.obj fun i => (g i).atV (j i) (X i)
  w i := (g i).w (j i) (X i)
  bound := w _

@[reducible] def chart (w : Bright g b d j) (p : PieceSeq g) :
    (w.rinse (fun i => (p i).X)).Chart where
  A := p.base b
  B := p.view d j
  q i := (p i).q
  r i := (p i).chart (j i)
  paints i := (p i).paints (j i)

end Bright

abbrev Ribbon (τ : ∀ i, (g i).Clip) (p s : PieceSeq g) :=
  ∀ i, Color (τ i) (p i) (s i)

namespace Ribbon

variable {p s : PieceSeq g} (c : Ribbon τ p s)
  {j k : ∀ i, J i}

def base (b : Bulk U C) : Mor (p.topBase b) (s.topBase b) :=
  b.plan.map _ _ fun i => (c i).arr

def view (d : Bulk U D) (j : ∀ i, J i) : Mor (p.topView d j) (s.topView d j) :=
  d.plan.map _ _ fun i => (c i).atR (j i)

def Exact : Prop := ∀ i, (p i).q.Carries (s i).q (c i).arr

def Carries (b : Bulk U C) : Prop :=
  (p.home b).Carries (s.home b) (c.base b)

theorem carries (vj : Bright g b d j)
    (h : c.Carries b) :
    (p.away d j).Carries (s.away d j) (c.view d j) := by
  have hl :=
    (vj.rinse (fun i => (p i).X)).tracks
      (vj.rinse (fun i => (s i).X))
      (fun i => (c i).arr) (fun i => (c i).atR (j i))
      (Eventually.of_forall fun i => (c i).follows (j i))
  exact (vj.chart p).carries (vj.chart s) hl h

def literal (d : Bulk U D) (j : ∀ i, J i) (e : c.Exact) :
    Mor (p.view d j) (s.view d j) :=
  d.plan.map _ _ fun i => (c i).map (e i) (j i)

theorem literal_square (d : Bulk U D) (j : ∀ i, J i) (e : c.Exact) :
    (p.away d j).Square (s.away d j) (c.view d j) (c.literal d j e) :=
  d.plan.sq_square _ _ _ _ _ _ _ _ fun i => (c i).square (e i) (j i)

theorem literal_natural (d : Bulk U D)
    (t : ∀ i, Thread (τ i) (j i) (k i))
    (hp : p.Narrow τ) (hs : s.Narrow τ) (e : c.Exact) :
    c.literal d j e ≫ₐ s.edge d t hs = p.edge d t hp ≫ₐ c.literal d k e := by
  unfold literal PieceSeq.edge
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  congr 1
  exact funext fun i => (c i).thread (e i) (t i) (hp i) (hs i)

@[reducible] def mid : PieceSeq g :=
  fun i => trim (p i) (s i) (c i).arr

omit [Serre.Available] in
theorem mid_narrow (hp : p.Narrow τ) (hs : s.Narrow τ) : c.mid.Narrow τ :=
  fun i => trim_narrow _ _ _ (hp i) (hs i) (c i).comm


theorem mid_hi (h : c.Carries b) :
    (c.mid.home b).hi = (p.home b).hi := by
  have k : (p.home b).hi ⊓ (c.base b).pull (s.home b).hi = (p.home b).hi :=
    inf_of_le_left (Mor.push_le_iff.mp h.hi)
  refine Eq.trans ?_ k
  unfold PieceSeq.home base
  rw [ULPlan.sq_hi, ULPlan.sq_hi, ULPlan.sq_hi, ← ULPlan.sub_pull, ← ULPlan.sub_inf]
  exact b.plan.sub_congr _ (fun i => trim_hi ..)

variable (w : ∀ i, (g i).Dye (fun u => aid ((g i).atV u (p i).X)))

@[reducible] def left : Ribbon τ c.mid p :=
  fun i => (c i).left (w i)
@[reducible] def right : Ribbon τ c.mid s :=
  fun i => (c i).right

omit [Serre.Available] in
theorem lex : (c.left w).Exact := fun _ => trim_left ..
omit [Serre.Available] in
theorem rex : c.right.Exact := fun _ => trim_right ..

theorem left_view : (c.left w).view d j = aid (p.topView d j) :=
  d.plan.map_aid _

theorem left_epic (vj : Bright g b d j) (h : c.Carries b) :
    ((c.left w).literal d j (c.lex w)).Epic := by
  apply ((c.left w).literal_square d j (c.lex w)).epic
  rw [left_view, Mor.aid_push]
  exact ((vj.chart c.mid).hi.symm.trans
    (congrArg (vj.rinse (fun i => (p i).X)).down (c.mid_hi h))).trans (vj.chart p).hi

theorem through {f}
    (hf : (p.away d j).Square (s.away d j) (c.view d j) f) :
    (c.left w).literal d j (c.lex w) ≫ₐ f = c.right.literal d j c.rex := by
  apply (((c.left w).literal_square d j (c.lex w)).seq hf).unique
  rw [left_view, Mor.aid_seq]
  exact c.right.literal_square d j c.rex

include w in
/-- Naturality through interval squares visible only after assembly. -/
theorem natural (vj : Bright g b d j) (h : c.Carries b)
    (t : ∀ i, Thread (τ i) (j i) (k i))
    (hp : p.Narrow τ) (hs : s.Narrow τ)
    {f f'}
    (hf : (p.away d j).Square (s.away d j) (c.view d j) f)
    (hf' : (p.away d k).Square (s.away d k) (c.view d k) f') :
    f ≫ₐ s.edge d t hs = p.edge d t hp ≫ₐ f' := by
  apply (c.left_epic w vj h).cancel.mp
  have hm := c.mid_narrow hp hs
  rw [← Mor.seq_assoc, ← Mor.seq_assoc _ _ f', through c w hf,
    (c.left w).literal_natural d t hm hp _, Mor.seq_assoc, through c w hf']
  exact c.right.literal_natural d t hm hs _

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
