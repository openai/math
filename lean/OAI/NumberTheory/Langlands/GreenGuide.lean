module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Green
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixProof

/-!
# Scope checks for Green

Upper-depth literal interpretation, specialization to compact steps.
-/

public section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Profile _root_.MeasureTheory

namespace ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : R.Place} {e : v.Eval} {X Y : R.C}

/-- Stabilization implies the upper-depth assertion in its prefix sense:
the sum of the reduced image and the prefix has the evaluated length of the
image, i.e., the quotient of the sum by the image has evaluated length zero. -/
lemma Done.prefix_length {f : Mor X Y} {s} (h : e.Done f.range.quot s)
    (hs : 0 ≤ s) {a b} (hab : s ≤ b - a) :
    let image := ((v.reduce a b).map f).range
    e.len ((v.slide a (b - s) a b Y).range ⊔ image).obj = e.len image.obj := by
  let := PrefixKit.proved R
  dsimp only
  rw [← (v.reduce_rightExact a b).sub_range, e.len_slide_sup _ _ _ hs,
    min_eq_left hab,e.len_reduce_sub]
  congr 1
  exact le_antisymm (e.trace_mono _ hab)
    ((ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp ((e.trace_le_loss ..).trans h))
end ArithmeticIntersections.Arith.Place.Eval

/-- Original compact-step scope. -/
lemma Base.GreenLaw.openStep {B : Base} {F : GField} {L} {t : Tape B.P L} {l : t.Label F.G}
    (h : B.GreenLaw F l) {A C H} (a : OpenStep A) (b : OpenStep C) (u : OpenStep H)
    (none : ∀ᵐ x ∂TimeGroup.kappa F.G, A x * C x = 0) {w} (hw : (H + A + C).mass < w) :
    B.GreenFormula F l w H A C := by
  refine h.braid ⟨h.step u,h.step a,h.step b,?_,by rwa [add_right_comm]⟩
  ext x
  rw [inf_apply]
  refine le_antisymm ?_ (le_min (A.nonneg x) (C.nonneg x))
  change _ ≤ 0
  by_contra! hx
  have op := (a.lsc.isOpen_preimage 0).inter (b.lsc.isOpen_preimage 0)
  have pos := op.measure_pos (TimeGroup.kappa F.G) ⟨x,lt_min_iff.mp hx⟩
  exact pos.ne' (measure_mono_null
    (fun _ e => (mul_pos e.1 e.2).ne') (ae_iff.mp none))

end OAI.NumberTheory.Langlands
