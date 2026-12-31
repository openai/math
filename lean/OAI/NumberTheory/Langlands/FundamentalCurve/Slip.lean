module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Facsimile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.KeepsOpt
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Slipping a lower page under a page

Approximation from below, using ambient optimizers retained on restricted wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

variable {X : W.N}

/-- Record a rational wire cut on a page. -/
abbrev slip {p} (r : (W.board U X).Rational p) : W.book U :=
  (W.quill U).spell X _ ((W.board U X).sat p).incl (by exact r.satMono_incl)

theorem page_slip {p} (r : (W.board U X).Rational p) :
    W.pageCut U (W.slip U r) = p := by
  change (W.board U X).fiber ((W.board U X).sat p).incl.range = _
  rw [Sb.range_incl, r.fiber_sat]

theorem show_le_show (p q : (W.board U X).Cut) :
    W.showCut U p ≤ W.showCut U q ↔ p ≤ q := by
  rw [← inf_eq_left, ← W.show_inf, (W.display U).injective.eq_iff, inf_eq_left]

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    (h : Camp W U l s)

omit [Ambient R] in
private theorem approx [R.Coherent] (A : R.Bundle) (ha : A.Neutral)
    {s : Set A.Cut} (k : A.KeepsOpt s)
    (p : A.Cut) (hp : p ∈ s) {d : ℝ} (hd : A.d p = d)
    {r : ℝ} (hr : r < rk p) :
    ∃ y ∈ s, y ≤ p ∧ r < rk y ∧ A.Rational y ∧ ∃ t, Jet.SlopeLower A y t := by
  obtain ⟨v, hv⟩ := exists_gt (max 0 (-d / (rk p - r)))
  obtain ⟨vpos, vgood⟩ := max_lt_iff.mp hv
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at vgood
  obtain ⟨y, hy, yb, best⟩ := k.optimum_Icc k.bot hp bot_le (by simp) []
    (by simp [CutTilt.Uses]) (-v)
  have h z (hz : z ≤ p) :
      A.d z + ((v * (rk z - rk y) : ℝ) : EReal) ≤ A.d y := by
    have h' : A.d z + ((v * rk z : ℝ) : EReal) ≤ A.d y + ((v * rk y : ℝ) : EReal) := by
      simpa [Bundle.payoff, sub_eq_add_neg] using best z ⟨bot_le,hz⟩
    simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← sub_eq_add_neg, ← mul_sub] using
      add_le_add_left h' (((-(v * rk y)) : ℝ) : EReal)

  have H := h p le_rfl
  rw [hd, ← EReal.coe_add] at H
  refine ⟨y,hy,yb.2,?_,?_, -v, fun z hz => ?_⟩
  · have e := H.trans (ha.nonpos _)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at e
    apply lt_of_mul_lt_mul_left _ vpos.le
    linarith only [e, vgood]
  · rw [← Bundle.d_ne_bot]
    exact ((EReal.bot_lt_coe _).trans_le H).ne'
  · rw [show -v * (rk y - rk z) = v * (rk z - rk y) by ring]
    exact h z (hz.trans yb.2)

local notation "Q" => W.quill U

include h in
theorem lower (a : W.book U) {r : ℝ} (hr : r < (W.deck U).H.rk ((Q).U a)) :
    ∃ (c : W.book U) (f : Mor c a), ((Q).U.map f).SatMono ∧
      r < (W.deck U).H.rk ((Q).U c) ∧
      ∃ k, Jet.SlopeLower (W.sheet U c) (W.printCut U c) k := by
  have keeps : (W.sheet U a).KeepsOpt {p | W.Has U (X := (Q).P a) p} := by
    have := h.regular.keepsOpt (W.toN ((Q).P a))
    change (W.sheet U a).KeepsOpt (Set.range (U.arithModel.cut (X := W.toN ((Q).P a)))) at this
    convert this using 1
    ext p
    exact ⟨fun hp => ⟨⟨p,hp⟩,rfl⟩, by rintro ⟨q,rfl⟩; exact q.property⟩

  rw [← W.print_rk] at hr
  obtain ⟨y,hy,le,gt,ry,k,lo⟩ := approx _ (W.neutral_ofN _) keeps
    _ (h.toBody.has _) ((h.toBody.degree _).trans (W.page_d U a)) hr
  let c := W.slip U (h.toBody.rational hy ry)
  have showC : W.printCut U c = y := by
    rw [printCut, page_slip]
    exact h.toBody.show_own hy
  have sub : ((Q).i c).range ≤ ((Q).i a).range := by
    refine (W.page_sat U a).le_iff.mpr ((W.show_le_show U _ _).mp ?_)
    exact showC.trans_le le
  obtain ⟨g,hg⟩ := ((Q).ok a).monic.exists_lift _ sub
  refine ⟨c,(Q).arr (aid _) g ?_, ?_, ?_, k, ?_⟩
  · erw [hg, AF.map_aid, Mor.seq_aid]
  · change g.SatMono
    exact (show (g ≫ₐ (Q).i a).SatMono by rw [hg]; exact (Q).ok c).of_seq ((Q).ok a).monic
  · erw [← W.print_rk U c, showC]
    exact gt
  · rw [showC]
    exact lo

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp
