module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Beat.Brake
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Evaluation fork stopping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

lemma fiber_sat_le {R : Arith} (A : R.Bundle) (X : A.Cut) : A.fiber (A.sat X) ≤ X := by
  rw [Bundle.sat]
  split
  next h => exact h.choose_spec.1.le
  next => simp

namespace Beat

variable {B : Base} [B.R.NeutralTensor]
  {T : Tower B} [SecondCountableTopology T.K] [T.high.CompactLaws] [T.high.ContactLaws]
  {r : ℝ} {t : Tape B.P r} {l : t.Label T.K}

lemma generic_kernel (h : T.high.IsTape l) (s : l.HasSlots)
    {f w} (o : l.slots.OK w f) (j : f.mass < w) :
    ((t.T w).map (l.slots.slot w f) (l.eval w f)).ker = l.kernel w f := by
  have c := f.mass_nonneg.trans j.le
  have d := h.rankedPackets.codim w c f
  rw [min_eq_right j.le] at d
  have a := s.valid.rank o
  rw [l.slots_mult] at a
  rw [← Bundle.fiber_ker]
  apply eq_of_le_of_rk_ge
  · rw [s.valid.eval_ker o c]
    exact fiber_sat_le ..
  change _ ≤ B.R.rank _
  rw [Bundle.rank_fiber]
  rw [← a,Bundle.rank_eq_rk,Bundle.rank_eq_rk,B.R.rk_exact
    ⟨(l.eval w f).ker.incl_monic,(l.eval w f).exact_ker,s.valid.eval_epic o j⟩] at d
  linarith
variable [B.R.TraceKit] (b : Beat) {q : LieQuotient T.K} {e}

/-- Stop at evaluations. -/
lemma drowse (h : T.high.IsTape l) (s : l.HasSlots)
    (m : Through q e) (o : l.slots.OK 2 (b.bark e)) (u : l.slots.OK 2 (b.bark eᶜ))
    {x : T.high.CompactPt} (rat : (B.compact x.label).canSpec.Rat)
    {d} (n : 0 ≤ d) (p : (b.brake q).fee (T.high.contact x) ≤ ENNReal.ofReal d) :
    (cold x.eval d).Stops (bip.lift (l.eval 2 (b.bark e)) (l.eval 2 (b.bark eᶜ))) := by
  have a : (b.bark e).mass < 2 := (b.mass_le m.measurableSet).trans_lt (by norm_num)
  have c : (b.bark eᶜ).mass < 2 := (b.mass_le m.compl.measurableSet).trans_lt (by norm_num)
  refine censor x.eval rat (s.valid.eval_epic o a) (s.valid.eval_epic u c)
    (generic_kernel h s o a) (generic_kernel h s u c) ?_
  have g := T.high.overlapLaw h x.label x.eval
  rw [Level.CompactLaws.compactPt_eval] at g
  have y := b.disjoint m.measurableSet
  have w : (b.bark e).mass + (b.bark eᶜ).mass ≤ 2 := by
    rw [b.mass_pair m.measurableSet]
    exact b.short.trans (by norm_num)
  exact ((g.length y w).trans (g.at_cap y (b.caps m) w n p).symm).le

end Beat
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
