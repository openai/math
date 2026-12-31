module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Stack
import Mathlib.Algebra.BigOperators.Fin

/-!
# Filtered arrows descend; bounding strictness defect
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

namespace Stack

variable {R : Arith} {A B D : R.Bundle} {n : ℕ}
  (s : Stack A n) (t : Stack B n)

def map (f : Mor A.obj B.obj) : Mor s.Y.obj t.Y.obj :=
  s.bus.map t.bus (fun i => (s.L i).map (t.L i) f)

theorem map_id : s.map s (aid _) = aid _ := by
  simp only [map, Layer.map_aid, Bus.map_id]

/-- A filtered arrow between good stacks. -/
structure Filtered (f : Mor A.obj B.obj) : Prop where
  left : s.Good
  right : t.Good
  at_ (j) : (A.map B f).push (s.c j) ≤ t.c j

namespace Filtered

variable {s t} {f : Mor A.obj B.obj}

theorem layer (h : s.Filtered t f) (i) : (s.L i).Sends (t.L i) f := by
  constructor
  · change (A.map B f).push (s.L i).lo ≤ (t.L i).lo
    rw [h.left.lo, h.right.lo]
    exact h.at_ _
  · change (A.map B f).push (s.L i).hi ≤ (t.L i).hi
    rw [h.left.hi, h.right.hi]
    exact h.at_ _

theorem seq {u : Stack D n} {g} (h : s.Filtered t f) (k : t.Filtered u g) :
    s.Filtered u (f ≫ₐ g) :=
  ⟨h.left, k.right, fun j => by
    rw [A.map_seq B D, Mor.seq_push]
    exact ((B.map D g).push_mono (h.at_ j)).trans (k.at_ j)⟩

theorem map_seq {u : Stack D n} {g} (h : s.Filtered t f) (k : t.Filtered u g) :
    s.map u (f ≫ₐ g) = s.map t f ≫ₐ t.map u g := by
  unfold map
  rw [← Bus.map_seq]
  exact congrArg _ (funext fun i => (h.layer i).map_seq (k.layer i))

theorem push_dry (h : s.Filtered t f) (x) :
    (s.Y.map t.Y (s.map t f)).push (s.dry x) ≤ t.dry ((A.map B f).push x) := by
  rw [map, dry, dry, Bus.map_dry]
  exact t.bus.dry.cash_mono (fun i => (h.layer i).carries_dry.push_cut_le x)

theorem push_wet (h : s.Filtered t f) (v : R.Place) (a b) (x) :
    ((v.reduce a b).map (s.map t f)).push (s.wet v a b x) ≤
      t.wet v a b (((v.reduce a b).map f).push x) := by
  rw [map, wet, wet, Bus.map_wet]
  exact (t.bus.wet v a b).cash_mono (fun i => ((h.layer i).carries_wet v a b).push_cut_le x)

private theorem loss (h : s.Filtered t f) {x y} (he : (A.map B f).push x ≤ y) (j) :
    gap (y ⊓ t.c j) ((A.map B f).push (x ⊓ s.c j)) =
      rk (y ⊓ t.c j) - rk (x ⊓ s.c j) + rk (x ⊓ (A.map B f).ker ⊓ s.c j) := by
  let g := A.map B f
  have h' : g.push (x ⊓ s.c j) ≤ y ⊓ t.c j :=
    le_inf ((g.push_mono inf_le_left).trans he)
      ((g.push_mono inf_le_right).trans (h.at_ j))

  have rank z : rk (g.push z) + rk (z ⊓ g.ker) = rk z :=
    (len R.G).sb_push_add g z
  rw [gap, inf_eq_right.mpr h', ← rank, ← sub_sub, inf_right_comm, sub_add_cancel]

private theorem trim (L : Layer B) (y) : L.dry.cut y = L.dry.cut (y ⊓ L.hi) := by
  rw [← L.dry.cut_print (L.dry.cut y), ← L.dry.cut_print (L.dry.cut (y ⊓ L.hi))]
  simp only [Layer.hi, Slice.print_cut, inf_assoc, inf_idem]

theorem deficit (h : s.Filtered t f) {x y} (he : (A.map B f).push x ≤ y) :
    gap (t.dry y) ((s.Y.map t.Y (s.map t f)).push (s.dry x)) ≤
      ∑ j, (rk (y ⊓ t.c j) - rk (x ⊓ s.c j) + rk (x ⊓ (A.map B f).ker ⊓ s.c j)) := by
  simp only [← h.loss he]
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (gap_nonneg ..) ?_
  rw [dry, dry, map, Bus.map_dry, t.bus.equal_dry.gap]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(h.layer i).carries_dry.push_cut, trim (t.L i) y, ← h.right.hi, ← h.left.hi]
  exact (t.L i).exact_dry.gap_cut ..

end Filtered
end Stack

variable {R : Arith} {A : R.Bundle} {n : ℕ} (v : R.Place)

theorem Stack.slide (s : Stack A n) (a b c d x) :
    (v.slide a b c d _).push (s.wet v a b x) ≤
      s.wet v c d ((v.slide a b c d _).push x) := by
  rw [Stack.wet, Banks.push_cash _ (s.bus.wet v c d) _ (fun _ => v.slide a b c d _)
    (fun i => v.slide_nat a b c d (s.bus.bank.put i))]
  refine (s.bus.wet v c d).cash_mono fun i => ?_
  have : ((s.L i).wet v a b).Carries ((s.L i).wet v c d)
      (v.slide a b c d _) (v.slide a b c d _) :=
    ⟨v.slide a b c d _, v.slide_nat _ _ _ _ (s.L i).i, v.slide_nat _ _ _ _ (s.L i).p⟩
  exact this.push_cut_le _

theorem Stack.translate (s : Stack A n) {a b c d} (h : width a b = width c d) (x) :
    v.translate h _ (s.wet v a b x) = s.wet v c d (v.translate h _ x) := by
  unfold Stack.wet Banks.cash
  rw [map_finset_sup]
  simp only [Function.comp_def, Bus.wet, Slice.cut, Layer.wet, Place.translate_push, Place.translate_pull]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
