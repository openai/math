/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.Sound
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard.Back

variable {a : Back z X X'} {b : Back z Y Y'} {F : z.sigX.Arr a.wire b.wire}
  {f : X ⟶ₕ Y} {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem Lifts.rebate (h : a.Lifts b F f f') (U : X.Sub) (V : Y.Sub) :
    a.label.rebate b.label f U V = Scale.sumOn z.primes (fun p =>
      2 * z.B * ((a.cold.pull U).image F).leak (b.cold.pull V) -
        ((z.red₂ p (a.cold.pull U)).image F).leak (z.red₂ p (b.cold.pull V))) := by
  unfold Curve.Bundle.rebate
  have : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  refine Scale.sumOn_congr z.primes (by legal) (by legal) ?_
  intro p hp
  rw [(h.arrow.spec hp).refund_eq_bar, z.roof.res_double, h.cold.leak a.good,
    (h.hot hp).leak (a.good_hot hp), a.pull_red hp, b.pull_red hp]

theorem affordable (U : X.Sub) (h : z.h.Mod (a.label.mark U)) :
    z.h.Mod (z.height (a.cold.pull U)) := by rtrop [a.mark U,a.cost,z.gaps]

theorem Lifts.grade (h : a.Lifts b F f f') (U : X.Sub) (V : Y.Sub)
    (hu : z.h.Mod (a.label.mark U)) (hv : z.h.Mod (b.label.mark V)) :
    a.label.mark U + b.label.mark V + a.label.rebate b.label f U V ≤ₐ[z.h.v]
      a.label.mark (f.stop U V) + b.label.mark (f.pass U V) := by
  rw [a.mark,b.mark,a.mark,b.mark,h.cold.stop,h.cold.pass a.good b.good,h.rebate]
  have : z.h.Light z.primes := ⟨by rtrop [z.gaps,z.r.light_mod z.primes]⟩
  have k := z.Q.ht_whereIn (a.cold.pull U) F (b.cold.pull V)
  rw [add_mul, one_mul] at k
  rtrop -triggers only [k, z.gaps, affordable U hu, affordable V hv, z.discount]

instance : z.yard.Graded where
  grade_mark := by
    intro _ _ _ _ a b f f' hf
    obtain ⟨F,h⟩ := hf
    exact h.grade

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
