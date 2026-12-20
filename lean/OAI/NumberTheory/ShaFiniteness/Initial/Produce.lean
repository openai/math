module

public import OAI.NumberTheory.ShaFiniteness.Initial.Plans
public import OAI.NumberTheory.RankCircuits.Analytic.PNT

import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Raw
import OAI.NumberTheory.ShaFiniteness.Initial.Thread
import OAI.NumberTheory.EllipticRank.Apex.Hospitality
import OAI.NumberTheory.EllipticRank.Star.Main
import OAI.NumberTheory.EllipticRank.Ambient.Fees
import OAI.NumberTheory.EllipticRank.Particle.Ready
import OAI.NumberTheory.EllipticRank.Geo.Relative
import OAI.NumberTheory.EllipticRank.SAM.Sampling
import OAI.NumberTheory.EllipticRank.Gate.Audience
import OAI.NumberTheory.EllipticRank.PlateBuild.Done
import OAI.NumberTheory.EllipticRank.XTR.Main
import OAI.NumberTheory.EllipticRank.Flux.Main
import OAI.NumberTheory.EllipticRank.XTR.Music
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.W.Rules

/-!
# Production retaining the additional data

As in OAI.NumberTheory.EllipticRank.Production (same ingredients, with stronger bridges).
-/

namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.EllipticRank OAI.NumberTheory.RankCircuits

public theorem produce : PNT.Effective ∧ Plans := by
  have := prismAPI
  have := Spectrum.wapi_of_prism
  have host := Apex.hospitality Star.star_done
  obtain ⟨fees,hp⟩ := Casting.fees host
  have geo := Geo.relative (fun c V => SAM.sampling c V)
  have raw := Casting.roster geo OAI.NumberTheory.EllipticRank.Gate.fullAudience host fees NSA.Oracle.ready
  have flux := Flux.reduction PlateBuild.build XTR.solver
  exact ⟨hp, Desk.planned flux Desk.sheet_music raw⟩

end OAI.NumberTheory.ShaFiniteness.Init
