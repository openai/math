module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Move

/-!
# Reading out relation feeds and splicing tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology RelA


open scoped Ac

namespace Strip

variable {C D : Ac} [Abel C] [Abel D] {X Y Z : C}
  {r : RelA X Y} {s : RelA X Z}

structure Safe (r : RelA X Y) : Prop where
  onto : r.range = ⊤
  single : r.mulVal = ⊥

theorem Safe.seq {t : RelA Y Z} (h : Safe r) (k : Safe t) : Safe (r ≫ᵣ t) where
  onto := by rw [range_seq, h.onto, push_top, k.onto]
  single := by rw [mulVal_seq, h.single, push_bot, k.single]

theorem safe_iso (e : IsoA X Y) : Safe e.hom.asRel := ⟨e.hom_epic.range,by simp⟩

theorem Safe.map {F : AF C D} (ex : F.Exact) (h : Safe r) : Safe (F.relMap r) where
  onto := by rw [← ex.sub_rel_range, h.onto, F.sub_top]
  single := by rw [← ex.sub_rel_mulVal, h.single, F.sub_bot]

def rel (q : Sq X Y) : RelA X Y := ofSb q.rel

theorem safe (q : Sq X Y) : Safe (rel q) where
  onto := top_unique fun y _ => q.exists_has y
  single := bot_unique fun _ h => q.uniq h (rel q).zero

theorem pull (q : Sq X Y) (p) : (rel q).pull p = q.pull p := by
  ext
  rw [mem_pull, q.mem_pull]
  rfl

theorem factor (d : r.dom = s.dom) (e : r.ker = s.ker) :
    r ≫ᵣ r.flip ≫ᵣ s = s := by
  rw [← RelA.seq_assoc]
  have k : r ≫ᵣ r.flip = s ≫ᵣ s.flip := by ext; rw [seq_flip_rel, seq_flip_rel, d, e]
  rw [k, RelA.seq_assoc, seq_flip_self]

theorem defect (h : Safe r) (k : Safe s) (d : r.dom = s.dom) (e : r.ker = s.ker)
    (l : Length C ℝ) : (r.flip ≫ᵣ s).defect l = 0 := by
  rw [RelA.defect_eq]
  nth_rw 1 [RelA.rank_eq_dom]
  rw [RelA.rank, range_seq, mulVal_seq, dom_seq, ker_seq,
    range_flip, mulVal_flip, pull_flip, ← d, ← e, push_dom, push_ker,
    d, e, push_dom, push_ker, h.onto, h.single, k.onto, k.single]
  simp

end Strip

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

open Strip

omit [R.NeutralTensor] in
theorem safe_limit {A B : Raw U R} (r : ∀ i, RelA (A.rep i) (B.rep i))
    (h : ∀ i, Safe (r i)) : Safe ((rawPlan U R).rel A B r) where
  onto := by
    rw [← ULPlan.sub_rel_range, funext (fun i => (h i).onto), ULPlan.sub_top]
  single := by
    rw [← ULPlan.sub_rel_mulVal, funext (fun i => (h i).single), ULPlan.sub_bot]

abbrev Voice (a : Port D X) (b : Port D Y) := ∀ i, RelA (a.y i).gen (b.y i).gen

variable (a b)

def mic (r : Voice a b) (i : I) : RelA ((amber U R X).rep i) ((amber U R Y).rep i) :=
  a.label i ≫ᵣ (air D).g.relMap (r i) ≫ᵣ (b.label i).flip

def sound (r : Voice a b) :=
  (rawPlan U R).rel (amber U R X) (amber U R Y) (mic a b r)

theorem readout_sb (e : a.c = b.c) (r : Voice a b) :
    c.readout (a := a.plus b) (fun i => (r i).sb) = (sound a b r).sb := by
  unfold sound
  rw [ULPlan.sb_rel]
  apply congrArg ((rawPlan U R).sub (amber U R (bip X Y)))
  funext i
  have k := (a.rope_plus c.v b e i).tag.pull ((air D).g.sub (r i).sb)
  erw [Mor.aid_push, ← AF.sb_relMap] at k
  refine k.trans ?_
  change ((a.label i).flip.prod (b.label i).flip).push _ = _
  rw [prod_push, RelA.flip_flip]
  rfl

abbrev Chirp (D : R.wires.SubRightAct (TimeGroup G)) (X Y : Clear U R) :=
  Voice (Port.idle D X) (Port.idle D Y)

include c in
theorem chirp (q : RelA (amber U R X) (amber U R Y))
    (h : Plain D (X := bip X Y) q.sb) :
    ∃ r : Chirp D X Y, sound _ _ r = q := by
  obtain ⟨p,hp⟩ := c.of_plain (c.plus (c.idle X) (c.idle Y) rfl) h
  let r : Chirp D X Y := fun i => ofSb (p i)
  have e : (fun i => (r i).sb) = p := funext fun i => sb_ofSb _
  refine ⟨r,(sbIso _ _).injective ?_⟩
  change (sound _ _ r).sb = q.sb
  rw [← c.readout_sb (Port.idle D X) (Port.idle D Y) rfl r, e, hp]

theorem label_idle (X : Clear U R) (i) :
    (Port.idle D X).label i = ((air D).giso (X.rep i)).inv.asRel := by
  change _ ≫ᵣ (air D).g.relMap (.refl _) = _
  rw [AF.relMap_refl, seq_refl]

set_option backward.isDefEq.respectTransparency.types false in
theorem label_splice (t : Chirp D X Y) (s : Voice a b)
    (tag : ∀ i, b.tag i = (t i).flip ≫ᵣ a.tag i ≫ᵣ s i) (i : I) :
    b.label i = (mic _ _ t i).flip ≫ᵣ a.label i ≫ᵣ (air D).g.relMap (s i) := by
  unfold mic
  rw [label_idle, label_idle]
  have j := flip_asRel ((air D).giso (X.rep i)).symm
  unfold Port.label
  erw [tag, (air D).exactG.relMap_seq, (air D).exactG.relMap_seq, AF.relMap_flip,
    flip_seq, flip_seq, RelA.flip_flip, j]
  simp only [RelA.seq_assoc]
  let e := (air D).giso (X.rep i)
  erw [← RelA.seq_assoc e.hom.asRel, ← seq_asRel e.hom e.inv, e.hom_inv, aid_asRel, refl_seq]
  rfl

variable {a b}

theorem splice (ha : c.Stable a) (s : Voice a b) (safeS : ∀ i, Safe (s i))
    (q : RelA (amber U R X) (amber U R Y)) (hq : Safe q)
    (t : Chirp D X Y) (ht : sound _ _ t = q)
    (tag : ∀ i, b.tag i = (t i).flip ≫ᵣ a.tag i ≫ᵣ s i)
    (lo : c.readout (a := a) (fun i => (s i).pull ⊥) = q.pull ⊥)
    (hi : c.readout (a := a) (fun i => (s i).pull ⊤) = q.pull ⊤) :
    c.Stable b ∧ sound a b s = q ∧
      ∀ p : Feed b, c.readout (a := a) (fun i => (s i).pull (p i)) = q.pull (c.readout p) := by
  have safe i := (safeS i).map (air D).exactG
  have bd : (b.rope c.v).Bounded := by
    obtain ⟨u,k⟩ := ha.bd
    refine ⟨u, k.mono fun i e => ?_⟩
    have l := ((air D).g.relMap (s i)).rank_le_src (len _)
    rw [RelA.rank, (safe i).onto, (safe i).single, Length.sb_top, Length.sb_bot, sub_zero] at l
    exact l.trans e
  let B := (b.rope c.v).obj bd
  let y : RelA (amber U R Y) B := (rawPlan U R).rel _ B b.label
  let mid i := a.label i ≫ᵣ (air D).g.relMap (s i)
  let v := (rawPlan U R).rel (amber U R X) B mid
  have kv : Safe v := by
    unfold v mid
    erw [ULPlan.rel_seq _ _ ((a.rope c.v).obj ha.bd), ha.rel]
    exact (safe_iso _).seq (safe_limit _ safe)
  have ky : y = q.flip ≫ᵣ v := by
    unfold y
    erw [funext (label_splice a b t s tag), ULPlan.rel_seq _ _ (amber U R X), ULPlan.rel_flip,
      ← ht]
    rfl
  have read (p : Feed b) : c.readout (a := a) (fun i => (s i).pull (p i)) =
      v.pull ((rawPlan U R).sub B (c.glow p)) := by
    unfold v
    rw [← ULPlan.sub_rel_pull]
    apply congrArg ((rawPlan U R).sub (amber U R X))
    funext i
    change (a.label i).pull ((air D).g.sub ((s i).pull (p i))) =
      (a.label i ≫ᵣ _).pull ((air D).g.sub (p i))
    rw [(air D).exactG.sub_rel_pull, seq_pull]
  have d : q.dom = v.dom := by
    have j := read ⊤
    erw [glow_top, ULPlan.sub_top, hi, pull_top, pull_top] at j
    exact j
  have e : q.ker = v.ker := by
    have j := read ⊥
    erw [glow_bot, ULPlan.sub_bot, lo, pull_bot, pull_bot] at j
    exact j
  refine ⟨?_,?_,?_⟩
  · have z : y.defect (len _) = 0 := ky.symm ▸ Strip.defect hq kv d e _
    unfold Stable Rope.Stable
    rw [← z]
    exact (U.ranked_transfers _).rel_defect _ B b.label
  · have k : mic a b s = fun i => mid i ≫ᵣ (b.label i).flip :=
      funext fun i => (RelA.seq_assoc ..).symm
    unfold sound
    erw [k, ULPlan.rel_seq _ _ B, ULPlan.rel_flip]
    change v ≫ᵣ y.flip = q
    rw [ky, flip_seq, RelA.flip_flip, factor d.symm e.symm]
  · intro p
    have w : c.readout p = y.pull ((rawPlan U R).sub B (c.glow p)) :=
      (rawPlan U R).sub_rel_pull _ B b.label (c.glow p)
    rw [w, read, ← seq_pull, ky, factor d e]

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
