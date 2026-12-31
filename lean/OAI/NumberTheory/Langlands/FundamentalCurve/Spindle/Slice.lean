module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mic
public import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scan.Clear

/-!
# Horizontal slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

namespace Strip

theorem rk_rel {C : Ac} [Abel C] [Measured C] {X Y : C} (q : Sq X Y) :
    rk q.rel = rk q.hi := by
  have h := RelA.rank_eq_len (len C) (rel q)
  have d : (rel q).dom = q.hi := by rw [← RelA.pull_top, pull, q.pull_top]
  have s : (rel q).sb = q.rel := RelA.sb_ofSb _
  rw [RelA.rank_eq_dom, d, s, (safe q).single, Length.sb_bot, sub_zero] at h
  exact (sub_left_inj.mp h).symm

variable {R : Arith}

private theorem bundle_of_segment (A : R.Bundle) (l h : A.Cut)
    {Y : R.G} (F : Form Y) (s : Sq A.gen Y) (lo : s.lo = l) (hi : s.hi = h)
    (k : A.form.Segment F s) :
    ∃ (B : R.Bundle) (s : Sq A.gen B.gen),
      s.lo = l ∧ s.hi = h ∧ A.form.Segment B.form s := by
  induction F using Form.induction with
  | h B => exact ⟨B,s,lo,hi,k⟩

theorem slice (A : R.Bundle) {l h : A.Cut} (e : l ≤ h)
    (hl : A.d l ≠ ⊥) (hh : A.d h ≠ ⊥) :
    ∃ (B : R.Bundle) (s : Sq A.gen B.gen),
      s.lo = l ∧ s.hi = h ∧ A.form.Segment B.form s := by
  obtain ⟨F,k⟩ := A.form.exists_segment (.interval l h)
    (by rw [Sq.interval_lo e, Bundle.d_form]; exact hl) (by rw [Sq.interval_hi, Bundle.d_form]; exact hh)
  exact bundle_of_segment A l h F _ (Sq.interval_lo e) (Sq.interval_hi ..) k

end Strip

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

theorem signal_pair (h : a.Valid) (p q : Feed a) :
    c.signal p + c.signal q ≤ c.signal (p ⊔ q) + c.signal (p ⊓ q) := by
  have t (x y : Feed a) : Tendsto (fun i =>
      ((a.rope c.v).B i).d (c.glow x i) + ((a.rope c.v).B i).d (c.glow y i)) U.f
      (𝓝 (c.signal x + c.signal y)) :=
    (EReal.continuousAt_add (.inl ((c.calm h).finite x))
      (.inr ((c.calm h).finite y))).tendsto.comp
      (((a.rope c.v).tendsto_value _).prodMk_nhds ((a.rope c.v).tendsto_value _))
  refine le_of_tendsto_of_tendsto (t p q) (t _ _) (.of_forall fun i => ?_)
  erw [c.glow_sup p q, c.glow_inf p q]
  exact Bundle.d_add_d_le _ _ _

structure Live (p : Feed a) (K) : Prop where
  read : c.readout p = K
  value : c.signal p = a.d K
  finite (i : I) : (a.y i).d (p i) ≠ ⊥

theorem live [U.CI] (h : a.Valid) {K} (g : Plain D K) (k : a.d K ≠ ⊥) :
    ∃ p : Feed a, c.Live p K := by
  obtain ⟨p,w⟩ := c.plain_wins h g
  rw [c.wins_iff] at w
  have e := (c.tendsto_signal p).eventually
    (lt_mem_nhds (w.2.symm ▸ k.bot_lt : ⊥ < c.signal p))
  let q : Feed a := fun i => if (a.y i).d (p i) = ⊥ then ⊥ else p i
  have eq : ∀ᶠ i in U.f, q i = p i := e.mono fun _ z =>
    ite_eq_right (EReal.add_ne_bot_iff.mp z.ne').1
  refine ⟨q, ?_, (tendsto_nhds_unique (c.tendsto_signal q)
    ((c.tendsto_signal p).congr' (eq.mono fun _ e => congrArg _ e.symm))).trans w.2, ?_⟩
  · rw [← w.1, readout_eq, readout_eq]
    apply ULPlan.sub_congr_ae
    exact eq.mono fun _ e => by rw [e]
  · intro i
    unfold q
    split
    · simp
    · assumption

include c in
theorem cancel (h : a.Valid) {K} (k : a.d K ≠ ⊥) : AddLECancellable (a.d K) := by
  rw [← EReal.coe_toReal (c.d_ne_top h _) k]
  exact EReal.addLECancellable_coe _

theorem nested [U.CI] (h : a.Valid) {J K} (f : Plain D J) (g : Plain D K)
    (j : a.d J ≠ ⊥) (k : a.d K ≠ ⊥) (e : J ≤ K) :
    ∃ p q : Feed a, c.Live p J ∧ c.Live q K ∧ p ≤ q := by
  obtain ⟨p,u⟩ := c.live h f j
  obtain ⟨q,v⟩ := c.live h g k
  have i : c.readout (p ⊓ q) = J := by
    erw [readout, c.glow_inf p q, (c.calm h).stable.cut_inf]
    rw [← readout, ← readout, u.read, v.read, inf_eq_left.mpr e]
  have s : c.readout (p ⊔ q) = K := by
    erw [readout, c.glow_sup p q, (c.calm h).stable.cut_sup]
    rw [← readout, ← readout, u.read, v.read, sup_eq_right.mpr e]
  refine ⟨p,p ⊔ q,u,⟨s,le_antisymm ?_ ?_,?_⟩,le_sup_left⟩
  · simpa [s] using c.signal_le (p ⊔ q)
  · apply (c.cancel h j).add_le_add_iff_right.mp
    have t := (c.signal_pair h p q).trans (add_le_add le_rfl (c.signal_le _))
    rw [u.value, v.value, i, add_comm (a.d J)] at t
    exact t
  · intro i
    exact (EReal.bot_lt_add_iff.mp (((EReal.add_ne_bot_iff.mpr ⟨u.finite i,
      v.finite i⟩).bot_lt).trans_le (Bundle.d_add_d_le ..))).1.ne'

abbrev Reel (a : Port D X) (b : Port D Y) :=
  ∀ i, Sq (a.y i).gen (b.y i).gen

structure Slice (q : Sq (amber U R X) (amber U R Y)) (a : Port D X) (b : Port D Y)
    (s : Reel a b) : Prop where
  valid : a.Valid
  stable : c.Stable b
  eq : a.c = b.c
  seg (i : I) : (a.y i).form.Segment (b.y i).form (s i)
  lo : c.signal (a := a) (fun i => (s i).lo) = a.d q.lo
  hi : c.signal (a := a) (fun i => (s i).hi) = a.d q.hi
  l : a.d q.lo ≠ ⊥
  h : a.d q.hi ≠ ⊥
  pull (p : Feed b) :
    c.readout (a := a) (fun i => (s i).pull (p i)) = q.pull (c.readout p)
  rel : c.readout (a := a.plus b) (fun i => (s i).rel) = q.rel

open Strip

theorem slice [U.CI] (q : Sq (amber U R X) (amber U R Y))
    (l : Plain D q.lo) (h : Plain D q.hi) (r : Plain D (X := bip X Y) q.rel)
    (v : a.Valid) (dl : a.d q.lo ≠ ⊥) (dh : a.d q.hi ≠ ⊥) :
    ∃ (b : Port D Y) (s : Reel a b), c.Slice q a b s := by
  obtain ⟨p,k,u,w,e⟩ := c.nested v l h dl dh q.lo_le_hi
  choose B s hs using fun i => Strip.slice (a.y i) (e i) (u.finite i) (w.finite i)
  obtain rfl : (fun i => (s i).lo) = p := funext fun i => (hs i).1
  obtain rfl : (fun i => (s i).hi) = k := funext fun i => (hs i).2.1
  obtain ⟨t,m⟩ := c.chirp (rel q) (by simpa only [rel, RelA.sb_ofSb] using! r)
  let b : Port D Y := ⟨a.c, B, fun i => (t i).flip ≫ᵣ a.tag i ≫ᵣ rel (s i)⟩
  obtain ⟨g,d,f⟩ := c.splice (b := b) (c.calm v).stable (fun i => rel (s i))
    (fun i => safe _) _ (safe q) t m (fun i => rfl)
    (by simp only [Strip.pull]; exact u.read)
    (by simp only [Strip.pull]; exact w.read)
  refine ⟨b,s,v,g,rfl,fun i => (hs i).2.2,u.value,w.value,dl,dh,?_,?_⟩
  · simpa only [Strip.pull] using! f
  · have j := c.readout_sb a b rfl (fun i => rel (s i))
    rw [d] at j
    simpa only [rel, RelA.sb_ofSb] using! j

namespace Slice

variable {c} {q : Sq (amber U R X) (amber U R Y)} {s : Reel a b}
  (g : c.Slice q a b s)
include g

theorem signal_pull (p : Feed b) :
    c.signal (a := a) (fun i => (s i).pull (p i)) = a.d q.lo + c.signal p := by
  have t := c.tendsto_signal (a := a) (fun i => (s i).lo)
  rw [g.lo] at t
  refine tendsto_nhds_unique (c.tendsto_signal _) ?_
  have j := EReal.continuousAt_add (p := (a.d q.lo, c.signal p))
    (.inl (c.d_ne_top g.valid _)) (.inl g.l)
  refine (j.tendsto.comp (t.prodMk_nhds (c.tendsto_signal p))).congr fun i => ?_
  have e := (g.seg i).d_pull (p i)
  simp only [Bundle.d_form] at e
  change tone a i _ + tone b i _ = tone a i _
  rw [tone, tone, tone, e, Sq.rk_pull, g.eq, mul_add, EReal.coe_add]
  ac_rfl

theorem hi_eq : a.d q.hi = a.d q.lo + c.signal (⊤ : Feed b) :=
  g.hi.symm.trans (g.signal_pull ⊤)

theorem calm : c.Calm b := by
  have k (p : Feed b) : a.d q.lo + c.signal p ≤ a.d (q.pull (c.readout p)) := by
    rw [← g.pull, ← g.signal_pull]
    exact c.signal_le _
  have x := c.cancel g.valid g.l
  refine ⟨g.stable, fun p => ?_, ?_, fun p e => ?_, fun p e => ?_⟩
  · intro h
    apply c.d_ne_top g.valid _
    exact top_unique ((by rw [h, EReal.add_top_of_ne_bot g.l] : ⊤ ≤ a.d q.lo +
      c.signal p).trans (k p))
  · intro h
    apply g.h
    rw [g.hi_eq,h,EReal.add_bot]
  · apply x.add_le_add_iff_left.mp
    simpa [e] using k p
  · apply x.add_le_add_iff_left.mp
    simpa [e,← g.hi_eq] using k p

theorem signal_rel :
    c.signal (a := a.plus b) (fun i => (s i).rel) = a.d q.hi := by
  rw [← g.hi]
  refine tendsto_nhds_unique (c.tendsto_signal _) ((c.tendsto_signal _).congr fun i => ?_)
  have e := (g.seg i).left
  rw [Bundle.bip_form, Bundle.d_form, Bundle.d_form] at e
  erw [tone, tone, ← e, ← Strip.rk_rel]
  rfl

end Slice

include c

theorem d_rel_le (ha : a.Valid) (hb : b.Valid) (e : a.c = b.c)
    (q : Sq (amber U R X) (amber U R Y)) :
    (a.plus b).d q.rel ≤ a.d q.hi := by
  rw [c.plus_degree ha hb e, ← c.degree ha,
    ← c.l.under_exact.sq_rel, ← c.l.under_exact.sq_hi]
  exact c.L.protoAdd.d_rel_le_hi (c.form a) (c.form b) _

theorem sat [U.CI] (ha : a.Valid) (q : Sq X Y)
    (l : a.d ((amber U R).sub q.lo) ≠ ⊥) (h : a.d ((amber U R).sub q.hi) ≠ ⊥) :
    ∃ b : Port D Y, b.Valid ∧ b.c = a.c ∧ a.Sat b q := by
  let m := amber_exact U R
  let t := m.sq q
  have el : t.lo = _ := m.sq_lo q
  have eh : t.hi = _ := m.sq_hi q
  have er : t.rel = (amber U R).sub q.rel := by
    rw [m.sq_rel, amber_bip]; exact Mor.aid_push _
  rw [← el] at l
  rw [← eh] at h
  obtain ⟨b,s,g⟩ := c.slice t (Scan.clear_plain D ⟨_,el.symm⟩)
    (Scan.clear_plain D ⟨_,eh.symm⟩) (Scan.clear_plain D ⟨_,er.symm⟩) ha l h
  have hb := c.valid g.calm
  have d : (a.plus b).d t.rel = a.d t.hi := by
    apply le_antisymm (c.d_rel_le ha hb g.eq t)
    rw [← g.signal_rel, ← g.rel]
    exact c.signal_le _
  refine ⟨b,hb,g.eq.symm,?_⟩
  simp only [Port.Sat, ← el, ← eh, ← er, d]
  exact ⟨trivial, by rw [← c.signal_top hb]; exact g.hi_eq, h⟩

theorem law [U.CI] : Law U D where
  moved _ _ _ := Scan.moved
  fixed z _ h := Scan.moved_fixed D h z
  closed := Scan.closed_plain D
  rk_move := Scan.moved_rk
  sup := Scan.moved_sup
  inf := Scan.moved_inf
  rect := Scan.moved_rect
  prod := Scan.moved_prod
  push := Scan.moved_push
  pull := Scan.moved_pull
  clear := Scan.clear c.w
  unique h l u x t a b pl pu _ _ := c.unique h l u x t a b pl pu
  degree := c.ok
  idle := c.idle
  zero := c.zero
  plus := c.plus
  col := c.col
  tensor := c.tensor
  move := c.move
  move_d h k _ _ := c.move_d h k
  sat := c.sat
  move_plus := c.move_plus
  move_tensor := c.move_tensor
  move_idle x := c.move_idle x
  one_move := c.one_move
  mul_move := c.mul_move

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
