module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Feature
public import OAI.MeasureTheory.Langlands.MeasurePatch.Charge.Minorant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSb

/-!
# Superadditivity and the charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open MeasureTheory.Langlands.MeasurePatch

variable {l : t.Label G} {s : Sample P G} [Ambient R]
variable (ht : t.Valid) (hl : l.Valid) (gen : Jet.GenericLaws l s)
variable {p : Jet.Port L} {w : ℝ}

include ht hl in
theorem packet_sup (valid : p.Valid w) (f g : Profile G) :
    p.F l w (f ⊔ g) = p.F l w f ⊓ p.F l w g := by
  cases p with
  | tape => exact (hl.kernel_laws ht valid).sup f g
  | slot => exact (hl.slot_laws ht _ w).sup f g

include ht hl in
theorem packet_inf (pkt : Jet.PacketLaws l) {f g : Profile G}
    (fit : p.Fits w (f ⊔ g)) :
    p.F l w (f ⊓ g) = p.F l w f ⊔ p.F l w g := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (pkt.anti fit.valid inf_le_left)
    (pkt.anti fit.valid inf_le_right))
  have eq := rk_sup_add_rk_inf (p.F l w f) (p.F l w g)
  rw [← packet_sup ht hl fit.valid, pkt.rank fit, pkt.rank (fit.mono le_sup_left),
    pkt.rank (fit.mono le_sup_right)] at eq
  rw [pkt.rank (fit.mono (inf_le_left.trans le_sup_left))]
  have e := congrArg (t.mult * ·) (f.mass_sup_add_mass_inf g)
  linarith

variable {ι : Type} (r : LatExpr ι) {x : ι → Input A G}
variable (ok : ∀ j, (x j).OK s)

include ht hl gen ok in
theorem superadd {e f g : Profile G}
    (fit : p.Fits w e) (hf : f ≤ e) (hg : g ≤ e) (dis : f ⊓ g = 0) :
    fee l s p w f r x + fee l s p w g r x ≤ fee l s p w e r x := by
  have bd := le_inf (Feature.eval_anti gen fit hf r ok) (Feature.eval_anti gen fit hg r ok)
  have top : eval l s p w f r x ⊔ eval l s p w g r x = ⊤ := by
    refine top_unique (le_trans ?_ (sup_le_sup
      (Feature.denom_eval gen (fit.mono hf) r ok)
      (Feature.denom_eval gen (fit.mono hg) r ok)))
    unfold Jet.Port.D
    rw [← (tLeft_rightExact _).sub_sup,
      ← packet_inf ht hl gen.packet (fit.mono (sup_le hf hg)),
      dis, gen.packet.zero fit.valid, AF.sub_top]
  unfold fee
  simp only [gap, top_inf_eq]
  have eq := rk_sup_add_rk_inf (eval l s p w f r x) (eval l s p w g r x)
  rw [top] at eq
  linarith [rk_mono bd]

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem restrict_le (f : Profile G) {a} (ha : MeasurableSet a) :
    f.restrict ha ≤ f := by
  intro y
  rw [Profile.coe_restrict]
  by_cases h : y ∈ a
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact f.nonneg_apply _

def charge (ht : t.Valid) (hl : l.Valid) (gen : Jet.GenericLaws l s) {f : Profile G}
    (fit : p.Fits w f) (r : LatExpr ι) (ok : ∀ j, (x j).OK s) :
    Charge (TimeGroup G) where
  value _ ha := fee l s p w (f.restrict ha) r x
  nonneg _ _ := gap_nonneg ..
  add {a b} ha hb sub := by
    have mono {u : Set (TimeGroup G)} (hu : MeasurableSet u) (ub : u ⊆ b) :
        f.restrict hu ≤ f.restrict hb := by
      intro y
      by_cases h : y ∈ u
      · simp [h,ub h]
      · simpa only [Profile.coe_restrict,Set.indicator_of_notMem h]
          using (f.restrict hb).nonneg_apply y
    apply superadd ht hl gen r ok (fit.mono (restrict_le f hb)) (mono ha sub)
      (mono _ Set.sdiff_subset)
    apply le_antisymm _ bot_le
    intro y
    change min _ _ ≤ 0
    by_cases h : y ∈ a
    · exact min_le_of_right_le (by simp [h])
    · exact min_le_of_left_le (by simp [h])

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
