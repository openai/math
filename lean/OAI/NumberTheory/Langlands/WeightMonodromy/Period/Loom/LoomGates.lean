module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.LoomAPI
public import OAI.NumberTheory.Langlands.ColumnFold
import Mathlib.Tactic.Abel

/-!
# Loom: static gates

Composite columns are evaluated by external additions and folds. Handles
keep *both* copies of the tags, so are split columns themselves and can
be folded against an auxiliary thread c. Full-column and kernel transport.

Negative signs on the work-to-next graphs realize composition with the
fold convention. In the thread/handle fold the analogous minus sign of
the *result* has no effect (same positive ray for a column or its negative).
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
open PageMatrix

variable {C : Canvas} {X : Type} [MetricSpace X] [Zero X] (s : Loom C X)
  {A : Type} [DecidableEq A]

set_option backward.isDefEq.respectTransparency.types false in
public lemma col_tag : prj (R := s.R) C.tag * s.col = 1 := by
  simp (disch := simp [Apart]) [col, Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]

set_option backward.isDefEq.respectTransparency.types false in
public lemma handle_tag : prj (R := s.R) C.tag * s.handleCol = 1 := by
  simp (disch := simp [Apart]) [handleCol, Matrix.mul_add, Apart.prj_inc, s.col_tag]

set_option backward.isDefEq.respectTransparency.types false in
public lemma handle_aux : prj (R := s.R) C.auxTag * s.handleCol = 1 := by
  simp (disch := simp [Apart]) [handleCol, col, Matrix.mul_add, ← Matrix.mul_assoc,
    Apart.prj_inc]

public lemma col_split : CSplit s.col := ⟨_, s.col_tag⟩

public lemma probe_split {c : Matrix C.Tags A s.R} (hc : CSplit c) :
    CSplit (s.col * c) := s.col_split.mul hc

public lemma thread_split {c : Matrix C.Tags A s.R} (hc : CSplit c) :
    CSplit (inc C.auxTag * c) := (show CSplit _ from ⟨_, prj_inc _⟩).mul hc

set_option backward.isDefEq.respectTransparency.types false in
public lemma stencil_split (P : s.Stripe) :
    CSplit (inc C.auxIn + inc C.auxTag * P) := by
  refine ⟨prj C.auxIn, ?_⟩
  simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]

public lemma ker_split (T : s.Stripeˣ) :
    CSplit (s.kerCol T) :=
  CSplit.mul ⟨_, prj_inc _⟩ ((CSplit.of_isUnit (T⁻¹).isUnit).mul ⟨_, prj_inc _⟩)

variable [CAT0Cone X]

noncomputable def joint : X :=
  s.book.cpos (inc C.auxTag + (inc C.tag + inc C.work2 * (s.g * s.f)))

set_option backward.isDefEq.respectTransparency.types false in
lemma fold_middle : ConeFold s.middle (s.minus C.work1) s.first s.joint := by
  unfold middle minus first joint
  apply s.book.cpos_comp
  · simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]
  · have p : prj (R := s.R) C.work1 *
        (inc C.auxTag + (inc C.tag + inc C.work1 * s.f)) = s.f := by
      simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]
    rw [p, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · exact ⟨prj C.tag, by
      simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fold_last : ConeFold s.last (s.minus C.work2) s.joint s.handle := by
  unfold last minus joint handle
  apply s.book.cpos_comp
  · simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]
  · have p : prj (R := s.R) C.work2 *
        (inc C.auxTag + (inc C.tag + inc C.work2 * (s.g * s.f))) = s.g * s.f := by
      simp (disch := simp [Apart]) [Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]
    rw [p, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [handleCol, col, Matrix.mul_assoc]
    abel
  · exact ⟨_, s.handle_tag⟩

variable [Fintype A]

omit [CAT0Cone X] in
lemma negCpos {x : Matrix C.I A s.R} (hx : CSplit x) :
    s.book.cpos (-x) = s.book.cpos x := by
  obtain ⟨p, hp⟩ := hx
  rw [s.book.cpos_split hp,
    s.book.cpos_split (show (-p) * (-x) = 1 by simpa)]
  simp

/-- Fold an input thread against a handle. -/
lemma foldHead {x : Matrix C.I C.Tags s.R}
    (p : prj (R := s.R) C.auxTag * (inc C.auxTag + x) = 1) (hx : CSplit x)
    {c : Matrix C.Tags A s.R} (hc : CSplit c) :
    ConeFold (s.book.cpos (inc C.auxTag + x)) (s.minus C.auxTag)
      (s.thread c) (s.book.cpos (x * c)) := by
  rw [thread, ← s.negCpos (s.thread_split hc)]
  apply s.book.cpos_comp p _ (hx.mul hc)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, prj_inc, Matrix.one_mul,
    Matrix.mul_neg, Matrix.add_mul]
  abel

public lemma fold_probe {c : Matrix C.Tags A s.R} (hc : CSplit c) :
    ConeFold s.handle (s.minus C.auxTag) (s.thread c) (s.probe c) :=
  s.foldHead s.handle_aux s.col_split hc

public lemma fold_basic :
    ConeFold s.handle (s.minus C.auxTag) (s.plus C.auxTag) s.basic := by
  simpa only [thread, probe, plus, basic, Matrix.mul_one] using s.fold_probe CSplit.one

omit [CAT0Cone X] [DecidableEq A] in
lemma thread_inc (i : A ↪ C.Tags) :
    s.thread (inc i) = s.plus (i.trans C.auxTag) := by
  rw [thread, inc_mul_inc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
public lemma fold_ker (T : s.Stripeˣ) :
    ConeFold (s.stencil T) (s.minus C.auxTag) s.tail (s.ker T) := by
  let q : s.Stripe := ↑(T⁻¹)
  let x : Matrix C.I C.Tags s.R := inc C.auxIn * q
  have hx : CSplit x := CSplit.mul ⟨_, prj_inc _⟩ (CSplit.of_isUnit (T⁻¹).isUnit)
  have p : prj (R := s.R) C.auxTag * (inc C.auxTag + x) = 1 := by
    simp (disch := simp [Apart]) [x, Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc]
  have e : s.stencil T = s.book.cpos (inc C.auxTag + x) := by
    apply s.book.cpos_eq_of_mul (s.stencil_split _).reg (CSplit.reg ⟨_, p⟩)
    · exact ⟨q, by rw [Matrix.add_mul, Matrix.mul_assoc, show T.val * q = 1 by exact T.mul_inv,
        Matrix.mul_one, add_comm]⟩
    · exact ⟨T, by rw [Matrix.add_mul, show x = inc C.auxIn * q from rfl, Matrix.mul_assoc,
        show q * T.val = 1 by exact T.inv_mul, Matrix.mul_one, add_comm]⟩
  rw [e, tail, ← s.thread_inc, ker, kerCol, ← Matrix.mul_assoc]
  exact s.foldHead p hx ⟨_, prj_inc _⟩

variable {B Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
  {rel : (B → X) → Y → Prop} {u : B → Loom C X} {v : Loom C Y}

/-- Carry a fold through the relation. -/
lemma Links.fold (l : Links rel) {a b x y : B → X} {a' b' x' y' : Y}
    (h : ∀ p, ConeFold (a p) (b p) (x p) (y p))
    (h' : ConeFold a' b' x' y')
    (ha : rel a a') (hb : rel b b') (hx : rel x x') :
    rel y y' := by
  rw [← funext (fun p ↦ (h p).eq), ← h'.eq]
  exact l.translate (l.add hx ha fun p ↦ (h p).pair.trans h'.pair.symm)
    hb ha (fun p ↦ (h p).parallel.symm) h'.transverse.opp.symm

public lemma Moves.handle (m : Moves rel u v) (l : Links rel) :
    rel (fun p ↦ (u p).handle) v.handle :=
  l.fold (fun p ↦ (u p).fold_last) v.fold_last m.last (m.minus _)
    (l.fold (fun p ↦ (u p).fold_middle) v.fold_middle m.middle (m.minus _) m.first)

lemma routes (l : Links rel) (m : Moves rel u v) : Routes rel u v where
  basic := l.fold (fun p ↦ (u p).fold_basic) v.fold_basic
    (m.handle l) (m.minus _) (m.plus _)
  probe _ _ hs h th := l.fold (fun p ↦ (u p).fold_probe (hs p)) (v.fold_probe h)
    (m.handle l) (m.minus _) th
  basis i := by
    classical
    apply l.fold (fun p ↦ (u p).fold_probe ⟨_, prj_inc i⟩) (v.fold_probe ⟨_, prj_inc i⟩)
      (m.handle l) (m.minus _)
    simp_rw [thread_inc]
    exact m.plus _
  ker Ts T st := l.fold (fun p ↦ (u p).fold_ker (Ts p)) (v.fold_ker T)
    st (m.minus _) (m.plus _)

public theorem loomAPI : LoomAPI := ⟨routes⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
