module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Warehouse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Tail

/-! Local depth of realized profiles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L} {S : Arith} {ι : Map L.H S}

open Gauge Filter Topology
variable {V : Set L.Pt} {p q : L.Pt → ℝ}

variable {v : S.Place} {r : v.Eval → L.Pt}

lemma Visit.total_read (c : D.Visit ι V v r) (e X) :
    D.total (r e) X = e.loss (ι.c X) :=
  iSup_congr (fun _ => congrArg _ (c.read e X _))

lemma Visit.push (c : D.Visit ι V v r) :
    MeasurePreserving r v.rawLaw ((eta L).restrict V) :=
  ⟨c.cont.measurable,c.law⟩

lemma Visit.inlet_cone (c : D.Visit ι V v r) (a : InCone (eta L) p) :
    InCone v.rawLaw (p ∘ r) :=
  ⟨fun _ => a.nonneg _, c.push.integrable_comp_of_integrable a.integrable.restrict⟩

lemma Visit.inlet_gap (c : D.Visit ι V v r)
    (a : InCone (eta L) p) (b : InCone (eta L) q) :
    rollGap v.rawLaw (p ∘ r) (q ∘ r) ≤ rollGap (eta L) p q := by
  have i := (a.integrable.sub b.integrable).abs
  refine le_trans ?_ (setIntegral_le_integral (s := V) i (.of_forall fun _ => abs_nonneg _))
  rw [← c.push.map_eq,integral_map c.push.measurable.aemeasurable]
  · exact le_rfl
  · rw [c.push.map_eq]
    exact i.restrict.aestronglyMeasurable

variable [TotalOnKit S]

lemma Warehouse.local_depth (P : D.Warehouse ι) (a : InCone (eta L) p) (c : D.Visit ι V v r) :
    ∀ᵐ e ∂v.law,
      e.loss (D.ideal ι p).quot = ENNReal.ofReal (p (r e)) := by
  obtain ⟨f,g,h,t⟩ := P.receipt ι a
  let k := ofIdeal (D.ideal ι p)
  have l : Tendsto (fun n => k.delta (g n) + rollGap (eta L) (D.depth (f n)) p)
      atTop (𝓝 0) := by
    have z := (P.lands h (ships t))
    simpa only [rollGap, add_zero] using (show Tendsto (fun n => k.delta (g n)) _ (𝓝 0)
      from Equivalent.symm z).add h.2.2
  have e : k.tail v =ᵐ[v.rawLaw] p ∘ r := by
    have b := c.inlet_cone a
    refine (rollGap_zero (tail_cone v k) b).mp
      (le_antisymm (ge_of_tendsto' l fun n => ?_) (rollGap_nonneg ..))
    refine (rollGap_triangle (tail_cone v k) (tail_cone v (g n)) b).trans
      (add_le_add (tail_gap v k (g n)) ?_)
    have eq : (g n).tail v = (D.depth (f n)) ∘ r := by
      funext e
      rw [Function.comp_apply,tail,depth,c.total_read,(ships t n).rank,
        loss_iso e (ships t n).iso.some]
    rw [eq]
    exact c.inlet_gap (P.depth_inCone _) a
  unfold k at e
  rw [tail_ideal] at e
  rw [EventuallyEq,v.ae_rawLaw] at e
  filter_upwards [e,v.loss_lt_top_ae (D.ideal ι p).quot] with w hw fin
  exact (ENNReal.ofReal_toReal fin.ne).symm.trans (congrArg _ hw)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
