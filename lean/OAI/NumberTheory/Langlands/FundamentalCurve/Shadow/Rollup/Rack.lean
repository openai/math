module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Bin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ToothFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.InnerLift
public import Mathlib.Data.Finset.NoncommProd

/-!
# Local collapse by coherent packing

Given a rack (coherently packing all words in rows I into a target
wire Z), we exhibit commuting switch operators, one per row in I,
and products over finite subsets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac Classical

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}

variable {I : Set P.I} {z : W.Live}


abbrev leaf (P : Pool W.Live) (i : P.I) := P.single _ i rfl

theorem within_leaf {i} (hi : i ∈ I) : Fits I (leaf P i) := by
  simpa [Fits,leaf]

structure Rack (I : Set P.I) (z : W.Live) where
  tooth (x : P.Word) : Fits I x → Tooth z.val x.obj
  fuse (x y : P.Word) (d) (a b) :
    (tooth x a).Fuse (tooth y b) (tooth (x.pair y d) (a.pair b))
  clear (x a) : W.score.Clear (tooth x a).e.hom

abbrev Socket.target (j : Socket I z) : P.Word := P.single z j.row j.wire

theorem Socket.dis (j : Socket I z) {x : P.Word} (a : Fits I x) :
    Disjoint j.target.rows x.rows := by
  simpa [target] using (fun h => j.fresh (a h) : j.row ∉ x.rows)

structure Panel (F : W.Frame d) (I : Set P.I) (z : W.Live) extends Rack I z where
  sound : F.Sound
  stable : F.screen.Stable

variable {F : W.Frame d}

namespace Panel

variable (r : Panel F I z) (j : Socket I z)

/-- Switch a whole word. -/
def switch (x : P.Word) (a : Fits I x) : d.R :=
  (r.tooth x a).switch F j.target x (j.dis a)

theorem switch_sq (x a) : r.switch j x a * r.switch j x a = 1 :=
  Tooth.switch_mul_self r.sound ..

theorem switch_pair (x y : P.Word) (d) (a : Fits I x) (b : Fits I y) :
    r.switch j (x.pair y d) (a.pair b) = r.switch j x a * r.switch j y b :=
  (r.fuse x y d a b).mul r.sound r.stable ..

def bit (i : P.I) : d.R :=
  if h : i ∈ I then r.switch j (leaf P i) (within_leaf h) else 1

private theorem commute_sq {x y : d.R} (hx : x*x=1) (hy : y*y=1)
    (h : (x*y)*(x*y)=1) : Commute x y :=
  calc
    x*y = x*((x*y)*(x*y))*y := by rw [h, mul_one]
    _ = y*x := by
      simp only [mul_assoc,hy,mul_one]
      rw [← mul_assoc,hx,one_mul]

theorem commute_bit (i l) : Commute (r.bit j i) (r.bit j l) := by
  by_cases e : i = l
  · rw [e]
  unfold bit
  split
  · split
    · apply commute_sq (r.switch_sq ..) (r.switch_sq ..)
      rw [← r.switch_pair j _ _ (by simp [leaf,e]), switch_sq]
    · exact Commute.one_right _
  · exact Commute.one_left _


private theorem same_slots (ctx : Ctx W.Live)
    {s t : ctx.pos → P.I} {a b c e} (h : ∀ i, s i = t i)
    (x : Mor (ctx.eval Subtype.val) (ctx.eval Subtype.val)) :
    F.put ⟨ctx,s,a,b⟩ x = F.put ⟨ctx,t,c,e⟩ x := by
  cases funext h
  rfl

theorem move_switch (x a) (p : P.Move) (hp : ∀ i ∈ I, p i = i)
    (l : Socket I z) (he : p j.row = l.row) :
    d.move p (r.switch j x a) = r.switch l x a := by
  unfold switch Tooth.switch
  rw [r.sound.move]
  apply same_slots
  rintro (k|k)
  · exact he
  · exact hp _ (a (x.slot_mem_rows k))

def bank (s : Finset P.I) : d.R :=
  s.noncommProd (r.bit j) (fun i _ l _ _ => r.commute_bit j i l)

theorem bank_union {s t} (h : Disjoint s t) :
    r.bank j (s ∪ t) = r.bank j s * r.bank j t :=
  Finset.noncommProd_union_of_disjoint h ..

theorem bank_empty : r.bank j ∅ = 1 := Finset.noncommProd_empty ..

set_option backward.isDefEq.respectTransparency.types false in
theorem bank_switch {s : Finset P.I} (hs : ↑s ⊆ I) (ne : s.Nonempty) :
    ∃ (x : P.Word) (a : Fits I x), x.rows = s ∧ ∀ j, r.bank j s = r.switch j x a := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert i s hi ih =>
    have hii := hs (Finset.mem_insert_self i s)
    have a := within_leaf hii
    rcases s.eq_empty_or_nonempty with rfl|n
    · refine ⟨_,a,by simp [leaf],fun j => ?_⟩
      simp [bank,bit,hii]
    · obtain ⟨x,b,rfl,e⟩ := ih (fun k h => hs (Finset.mem_insert_of_mem h)) n
      have dis : Disjoint (leaf P i).rows x.rows := by simpa [leaf]
      refine ⟨_,a.pair (h := dis) b,by simp [leaf],fun j => ?_⟩
      rw [r.switch_pair j _ _ _ a b, ← e]
      unfold bank
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      simp [bit,hii]

theorem bank_sq {s : Finset P.I} (hs : ↑s ⊆ I) :
    r.bank j s * r.bank j s = 1 := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [bank_empty]
  obtain ⟨_ ,_,-,e⟩ := r.bank_switch hs ne
  rw [e, switch_sq]

theorem bank_mem {s : Finset P.I} (hs : ↑s ⊆ I) :
    r.bank j s ∈ d.onWord (insert j.row s) := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [bank_empty]
  obtain ⟨x,a,rfl,e⟩ := r.bank_switch hs ne
  have rows : (j.target.pair x (j.dis a)).rows = insert j.row x.rows := by simp [Socket.target]
  rw [e, ← rows]
  exact r.sound.mem ..

theorem move_bank {s : Finset P.I} (hs : ↑s ⊆ I)
    (p : P.Move) (hp : ∀ i ∈ I, p i = i)
    (l : Socket I z) (he : p j.row = l.row) :
    d.move p (r.bank j s) = r.bank l s := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [bank_empty]
  obtain ⟨_,_,-,e⟩ := r.bank_switch hs ne
  rw [e,e,r.move_switch _ _ _ p hp l he]

variable [W.Laws]

theorem bank_clear {s : Finset P.I} (hs : ↑s ⊆ I) :
    ∃ u a, F.put u a = r.bank j s ∧ W.score.Clear a := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨P.emptyWord,_,by rw [bank_empty,r.sound.aid], W.clear_aid _⟩
  obtain ⟨x,b,-,e⟩ := r.bank_switch hs ne
  exact ⟨j.target.pair x (j.dis b),_,(e j).symm,(r.tooth x b).clear_flip (r.clear x b)⟩

theorem bank_gain {s : Finset P.I} (hs : ↑s ⊆ I) (ne : s.Nonempty) {u v : P.Word}
    (hu : j.row ∉ u.rows) (hv : insert j.row (u.rows \ s) ⊆ v.rows) :
    Gain F (fun g => r.bank j s * g * r.bank j s) u v := by
  obtain ⟨x,a,rfl,e⟩ := r.bank_switch hs ne
  obtain ⟨y,hy⟩ := P.exists_word (u.rows \ x.rows)
  have dis : Disjoint x.rows y.rows := hy.symm ▸ Finset.disjoint_sdiff
  have dis' : Disjoint j.target.rows y.rows := by simp [Socket.target,hy,hu]
  rw [e]
  refine (Tooth.gain_switch r.sound r.stable _ _ _ (j.dis a) dis' dis
      (r.tooth x a) (r.clear x a)).outer r.sound ?_ ?_
  · rw [Pool.Word.rows_pair,hy,Finset.union_sdiff_self_eq_union]
    exact Finset.subset_union_right
  · simpa [Socket.target,hy]
