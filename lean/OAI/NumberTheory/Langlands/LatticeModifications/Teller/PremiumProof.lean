module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PremiumAPI.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Funding

/-!
# Pay comparison via a common reel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Bullseye Supply Emission

-- Composite projection defeq.
set_option backward.isDefEq.lazyProjDelta false in
theorem premiumAPI [Forge.DialLaw] [DayLaw] [SpanLaw] [StrikeAPI] [TopUpAPI]
    [DepositLaw] [AngleLaw] [CanvasLaw] [CastLaw] : PremiumAPI := by
  constructor
  intro I K _ T R S _ Y U F m p q P D E b n r s w fit fit' cover ok c
  obtain ⟨_,cap,cap'⟩ := cover.capital
  let := Fintype.ofFinite P.footing.Ray
  have pair := sight fit.letter fit'.letter (spans_spokes P fit.healthy)
    (fit.supplies cap) (fit'.supplies cap')
  have transfer : TopUp D.paper E.paper P.bill r :=
    top_up fit.letter fit'.letter w.pos cover.telescope pair
  have both : Y.Both U b n F m := ⟨fit.age,fit'.age⟩
  exact transfer (A := Y.yr.scene U F m) (B := Y.wide.scene U F m)
    (i := .id _) (t := E.door)
    fit.age.choose_spec.prod.valid.ready fit'.age.choose_spec.prod.valid.ready
    (fit.loaded c) (fit'.loaded c) (SpanLaw.widens w both c) ok

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
