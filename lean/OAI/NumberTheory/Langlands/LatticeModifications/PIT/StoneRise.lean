module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneClear
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SurgeSlip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice

/-!
# Positive trials rise to unary clearance

For an office and backbone displacement rill, quote each cast challenge
at the fixed yaw correction. At fixed rill-step, a preview proves
negligible loss (on skewed-word solution), and high price full at
that width (on the ordinary root). Thus trims are patient.
Along the shrinking rill steps, the pulse is thus a surge. Move to a
slow diagonal stair: its pulse is vacant. Though now no preview is
promised, the bids still win pointwise there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {o : Office M D} {t : Term I D} {c : Challenge M t}

private theorem patient_bid (K : Keystone e o)
    {x : TestCase M D} (h : c.Valid e) (v : c.Placed e x)
    (b : c.Offer e.region x.caster.text)
    (bw : ∀ᶠ i in e.st.U.f, b.Wins (c.request o x.caster.tag.yaw) i)
    (pr : c.Preview e.st o (x.caster.sheet M) x.stamp.mark)
    (top : OrdLE e.st (x.caster.tag+t.tag).width ⊤ (o.duo.hi (x.caster.tag+t.tag).yaw)) :
    Patient e.st o.lamp x.stamp.mark
      (B := roots e.region (together x.caster.text t.text))
      (fun i => (b.bid i (o.mask i)).coin) := by
  have w := K.aboard.toFoundation.wealth
  have d := v.dyed K.aboard.toAdjusted K.basic h
  have r := d.root K.aboard.toAdjusted ((d.slip w K.basic.bank).mono fun _ j => j.1)
  exact patient_of_bids K.floor (fun i => (K.aboard.furnished i).toGood)
    (bw.mono fun _ z => ⟨z.paid,z.loss⟩)
    (top _ _ r.2) (v.shortage K.basic w pr)

theorem Keystone.buoyant [BidLaw] (K : Keystone e o)
    (p : Rill e o) : p.Buoyant := by
  intro t c h a r preview
  have := r.start.ci
  obtain ⟨mk,g⟩ := BidLaw.maker c
  let q := c.request o (-t.tag.yaw)
  let bid := fun X => Challenge.offer mk e.region X (fun i _ => q.bill i)
  let x := fun n => a.sample (p.d t.tag n)
  let X := fun n => (x n).caster.text
  let Y := fun n => together (X n) t.text
  have w := K.aboard.toFoundation.wealth
  have s := h.start.approaches.supports
  have v (n) : c.Placed e (x n) :=
    r.place K.basic h (p.cash r.start s n) (p.d_live _ _)
  have live (n) : ∀ᶠ i in e.st.U.f, q.Live e.region (X n) i :=
    (v n).live K.basic h K.fluent
  have wins (n) : ∀ᶠ i in e.st.U.f, (bid (X n)).Wins q i :=
    (live n).mono fun _ l => g.wins _ _ _ _ _ l rfl
  have surge : Surge e.st o.lamp (Y := Y)
      (fun n => Pulse.coin (bid (X n)).pulse o.toViewer) := by
    let f (n) : Coins M (roots e.region (Y n)) :=
      fun i => ((bid (X n)).bid i (o.mask i)).coin
    refine K.aboard.toFoundation.calm.ticket (m := fun _ => a.stamp.mark) (f := f)
      K.aboard.toAdjusted (fun i => (K.aboard.furnished i).toGood) K.basic.bank w
      (.of_forall fun n => ?_) p.small ?_
    · rw [← p.width_d t.tag n]
      exact (v n).dyed K.aboard.toAdjusted K.basic h
    · filter_upwards [preview] with n pr
      apply patient_bid K h (v n) (bid (X n)) (wins n) pr
      change OrdLE _ (p.d t.tag n + t.tag).width _
        (o.duo.hi (p.d t.tag n + t.tag).yaw)
      rw [p.width_d,p.yaw_d]
      exact p.tall n
  have dr := p.drift r.start s
  have ld := Sluggish.yearly (.of_forall live)
  obtain ⟨k,tk,j⟩ := dr.and (ld.and surge.vacant)
  obtain ⟨u,l,z⟩ := j k tk (.of_forall fun _ => le_rfl)
  let Z := (a.sample (p.dx t.tag k)).caster.text
  refine ⟨_,u,p.dx_blank _ _,bid Z,g.backed _ _ _,?_,z⟩
  filter_upwards [l] with i l
  exact g.wins _ _ _ q _ (l.same (Y := Z) rfl) rfl

theorem Keystone.kept [BidLaw] [Serre.Available.{0}]
    (K : Keystone e o) (l : o.Laws e) :
    Kept e (fun r => r = o.reader e.st.U) :=
  K.rill.elim fun p => Rill.Buoyant.kept (p := p) (K.buoyant p) K l

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
