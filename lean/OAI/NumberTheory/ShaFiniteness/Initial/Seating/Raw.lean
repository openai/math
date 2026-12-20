module

public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Roster
public import OAI.NumberTheory.EllipticRank.Ambient.Rehearsal

import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Boat
import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Delivery
import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Schedule
import OAI.NumberTheory.EllipticRank.Ambient.Sections.Sections
import OAI.NumberTheory.EllipticRank.Ambient.Blues.Guard
import OAI.NumberTheory.RankCircuits.Rectangle.Install.Bind

/-!
# Raw station construction retaining the colors

Follows OAI.NumberTheory.EllipticRank.Ambient.Perform, inlining the last
part to specify which engagements and which delivery to use,
and prove the stronger conclusion.
-/

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA
open scoped Performance

set_option synthInstance.maxSize 4096

variable [PrismAPI] [Spectrum.WAPI]

theorem Run.funded (z : Run) [z.toPlayhouse.OffBook] (hc : z.press.toPlant.Colored)
    (supplies : Provisions z.p) (refund : z.NilSale) :
    ∃ d : z.Engagement, (z.plates d.printing).Seated := by
  obtain ⟨a,can⟩ := z.span.2.1
  obtain ⟨p,col⟩ := z.blues z.span refund
  let := z.span.1
  let b := z.boat p z.flotilla
  let := z.fair supplies col
  exact ⟨⟨z.span.1,a,can, (z.plates p).stitch b.stencil,
           z.stitch_colored col _, b.fitted,b.gauges,b.air,b.wind⟩, z.seated hc p⟩

theorem Playhouse.funded (z : Playhouse) (hc : ∀ v, (z.fuel v).toPlant.Colored)
    (supplies : Provisions z.p) (retail : ★[q := pamphlet z.p](q.Retail)) :
    ∃ b : Showpiece z, b.Premiere ∧ Gauges (b.plates .mid .big) ∧ (b.plates .mid .big).Seated := by
  let := z.off_book supplies (by pstd with retail; exact retail)
  choose f hf using fun v r => (z.gala v r).funded (hc v) supplies z.nilSale
  let d : CurtainCall z := ⟨f⟩
  exact ⟨d.piece, ⟨d.ready,d.signed,playhouse_veto z supplies⟩, d.gauges, hf .mid .big⟩

public theorem roster (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) :
    Roster := by
  -- As in Casting.premiere.
  obtain ⟨K0,lo,uni⟩ := fees
  refine ⟨K0,lo,?_⟩
  intro a cost i
  obtain ⟨s,pre,h⟩ := premises geo host uni a cost i
  obtain ⟨q,rfl,bits,goods⟩ := choreography s pre
  obtain ⟨p,e,ink⟩ : ∃ p, pamphlet p = q ∧ ★(p.Inked) := by
    have house := pre.privileges
    standardize with house
    exact booking gate q house.house
  have scene : sceneOf p = ★(q.toScenery) := by
    standardize with e; subst q; rfl
  have supplies : Provisions p := by
    refine ⟨scene.symm ▸ pre, ?_, ink⟩
    rw [←runbits_succ]
    have : ★(p.bits) = ★(q.bits) := by standardize with e; subst q; rfl
    rw [this,bits]
  let z := supplies.playhouse ready FQ.delivery
  obtain ⟨b,ok⟩ := z.funded (fun _ => FQ.colored _) supplies
    (show ★[q := pamphlet p](q.Retail) by standardize with e goods; subst q; exact goods)
  refine ⟨z,b, Soundstage.match_of_stage ?_, ok⟩
  change snapshot (sceneOf p) = _
  rwa [scene]

end OAI.NumberTheory.EllipticRank.Casting
