module

public import OAI.NumberTheory.Langlands.RateAtlas

/-!
# Rate atlases after a change of units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

variable {a b w : PosReal}

lemma RateAtlas.addRebase (h : a + b = w) (c : PosReal) : a / c + b / c = w / c := by
  subst w
  exact Subtype.ext (add_div (a : ℝ) b c).symm

lemma RateCopies.rebase {k} (h : RateCopies k a w) (c : PosReal) :
    RateCopies k (a / c) (w / c) := by
  change (k : ℝ) * ((a : ℝ) / c) = (w : ℝ) / c
  unfold RateCopies at h
  rw [← mul_div_assoc, h]

/-- To get rate `w` after geometric rates are multiplied by `c`, use
the former rate `w / c`. -/
def RateAtlas.rebase {K} (R : RateAtlas K) (c : PosReal) : RateAtlas K where
  rep w := R (w / c)
  join h := R.join (addRebase h c)
  pick h := R.pick (h.rebase c)
  map_join h := R.map_join (addRebase h c)
  pick_one a := R.pick_one (a / c)
  pick_zero h g := R.pick_zero (h.rebase c) (addRebase g c)
  pick_succ h g := R.pick_succ (h.rebase c) (addRebase g c)
  pick_pick h g := R.pick_pick (h.rebase c) (g.rebase c)

end OAI.NumberTheory.Langlands
