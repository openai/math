module

public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Tail and prefix

Paper 4, prefixes (§rates:tail). We use **physical units** here; no scaling
of length. In particular prefix of width h uses translation by h.

* `tail o x D q`: o is the reference, x the endpoint lattice of duration
  D and q the threshold per unit duration.
  With final duration D₀ as in the paper one takes D = D₀ / M² and
  q = (Mν)² + s. Here we use the tail **without** bottom truncation;
  to match the paper take its join with o shifted down by D₀ / M. That
  truncation doesn't affect prefixes up to width D₀ / M.
* `prefixCut o E h`: lattice representing the prefix of E as a subobject
  modulo o.

Neither needs that o or x are states, or even the metric structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Tail lattice -/
def tail (o x : X) (D q : ℝ) : X :=
  o ⊓ shift x (-(D * q))

/-- Lattice lifting the prefix -/
def prefixCut (o E : X) (h : ℝ) : X := o ⊔ shift E h

variable {D q h : ℝ} {o x E : X}

theorem tail_le : tail o x D q ≤ o := inf_le_left

theorem tail_antitone (hD : 0 ≤ D) : Antitone (tail o x D) :=
  fun _ _ h => inf_le_inf le_rfl
    (shift_mono le_rfl (neg_le_neg (mul_le_mul_of_nonneg_left h hD)))

theorem le_prefixCut : o ≤ prefixCut o E h := le_sup_left

theorem prefixCut_le (hE : E ≤ o) (hh : 0 ≤ h) : prefixCut o E h ≤ shift o h :=
  sup_le ((shift_zero _).symm.trans_le (shift_mono le_rfl hh)) (shift_mono hE le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications
