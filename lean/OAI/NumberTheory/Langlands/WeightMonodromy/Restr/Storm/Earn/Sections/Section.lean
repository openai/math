module

public import OAI.NumberTheory.Langlands.AR.Boxes
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Dual sections

Exact rank formula in the context of Paper 7, wild-contact, "Boxes and dual sections".

Here `I` indexes all places of the arithmetic system `R`;
`V` indexes the finitely many selected places via `e`; `n` gives weights.

`M.box X a` plays V (dual sections) of the paper, with floor vector a
and geometric object X playing B_d. Eligible degree means nonnegative floor
degree `Boxes.degree n e a`. Then for window tests D:

* their realizations read to the dual sections (`M.base`, `M.read`), giving `M.span D`;
* its rank is the minimum over the actual generic subobjects;
* full windows at the critical total depth read isomorphically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open AR AR.Boxes
open scoped Ac

variable {I V : Type} {n : I → ℝ} [Fintype V] {e : V → I} {R : AR n}

/-- Dual sections with the sharp rank formula. -/
structure Sections (M : Boxes e R) : Prop where
  scales v : (M.base v).Scales (n (e v))
  size X a : len M.C (M.box X a) = max (Boxes.degree n e a) 0 * len R.G (R.gen X)
  ch v X {a l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    (M.base v).map ((R.win (e v) X).ch l t l' t') ≫ₐ M.read v X a l' t' = M.read v X a l t
  natural v {X Y} (f : Mor X Y) {a b} (hab : a ≤ b) {l} (hla : l ≤ a v) (t) :
    M.read v X a l t ≫ₐ M.shrink f a b =
      (M.base v).map (((R.win (e v)).map f).seg l t) ≫ₐ M.read v Y b l t
  minimum {X a t} (D : Boxes.Stack e R X a t) (ha : 0 ≤ Boxes.degree n e a) (ht : a ≤ t) :
    IsLeast (Set.range (score D)) (rk (M.span D) : EReal)
  fill X {a b} (hab : a ≤ b) (hb : Boxes.degree n e b = 0) :
    (bipro.desc fun v => M.read v X a (a v) (b v)).IsIso

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
