module

import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode

/-!
# Warming by short strips

A single griddle gives the earnings lower bound for a pair of
strips when the purchaser's strip receives near its budget. It can
be used even with just approximate charges; both the hypothesis and
the conclusion allow error additive in an arbitrary upper bound on
the budget.

In particular the criterion doesn't break down as volumes approach
zero. The budget measures just a selected local mass, not necessarily
a bound on total normalized rank as the era varies.

The pair of prices on the product consists of an implicit entry price
and an explicit floor price `c`. The strips may correspond to raising prices
on (part of) a collar only, so we don't need any of the pairs of prices
to be scalar translates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y Z : Wire g} {S : Type*} {σ : Type}

namespace Register

variable (p : Register U g S X) (q : Register U g S Y) (r : Register U g S Z)

def gain (a a' : S → ℝ) : ℝ :=
  p.crate.value a' - p.crate.value a

/-- Budget `μ` (per unit strip height) suffices. Apertures are normalized so
the payer uses aperture one; the context uses aperture `C` or less. -/
def Griddle (L : Shelves g) (f : Pair X Y Z) (n : ℕ) (d : ℝ → ℝ)
    (a a' b b' c : S → ℝ) (w C μ : ℝ) : Prop :=
  ∀ (e u : ℝ), 0 < e → 0 < u → μ ≤ u →
    w * (μ - d e * u) ≤ q.gain b b' →
      p.Honors q r L f a b c (d e * w * u) (p.gain a a' - e * w * u * C ^ n)


end Register

namespace Register

open Pillar (addC Orchard)

variable {p : Register U g S X}

/-- Scalar gain. -/
lemma Fiscal.gain_shift {r} (hf : p.Fiscal r)
    {a : S → ℝ} {w : ℝ}
    (ha : 0 ≤ a) (hd : p.crate.Deep w) (hr : p.crate.Room (addC a w)) :
    p.gain a (addC a w) = w * r := by
  have hr' : p.crate.Room a := by
    obtain ⟨_, t, ht, hi⟩ := hr
    exact ⟨ha, t, ht, fun x => le_trans
      (le_add_of_nonneg_right hd.1) (hi x)⟩
  exact sub_eq_iff_eq_add'.mpr (hf.special.value_shift hr' hd hr)

end Register

namespace Register
open Pillar (addC Orchard)

variable {O : Orchard σ}
  {p : Register U g O.S X} {q : Register U g O.S Y} {r : Register U g O.S Z}
  {L : Shelves g} {x y : σ → ℝ} {d : ℝ → ℝ} {f : Pair X Y Z}

/-- In the ordinary debit case all prices are uniform (no collar).
Use griddles with the apertures requested by Warm. -/
lemma warm_of_griddle
    (hd : Dimmer d)
    (hdut : ¬O.credit)
    (hp : p.Fiscal (O.gross x))
    (hq : q.Fiscal (O.gross y))
    (hb : ∃ proto, p.Blend q r f proto)
    (cook : ∀ (a b : O.Fee) (m h : ℝ),
      O.Valid a → O.Live y b → 1 ≤ m →
      O.weak (m • y - x) (m • b - a) →
      0 < h → p.crate.Deep h →
      p.crate.Room (addC a h) → q.crate.Room (addC b h) → r.crate.Room (addC (a+b) h) →
      p.Griddle q r L f O.dim d a (addC a h) b (addC b h) (addC (a+b) h)
        h m (O.gross y)) :
    p.Warm O q r L d x y f := by
  intro a b m h ha hl hm hw hh dp ra rb rc u e hu hg he
  have dq : q.crate.Deep h := by
    refine ⟨hh.le, ?_⟩
    obtain ⟨_, hb⟩ := hb
    filter_upwards [dp.2, hb.blend.width] with i hi hw
    rwa [hw.2, ← hw.1]
  have high : h * (O.gross y - d e * u) ≤ q.gain b (addC b h) := by
    rw [hq.gain_shift (hl.valid.nonneg hdut) dq rb]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (hd e he).le hu.le)) hh.le
  rw [← hp.gain_shift (ha.nonneg hdut) dp ra]
  exact cook a b m h ha hl hm hw hh dp ra rb rc e u he hu hg high

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
