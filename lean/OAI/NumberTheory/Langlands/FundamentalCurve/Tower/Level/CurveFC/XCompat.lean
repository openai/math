module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

/-! Compatibility along X → C. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CurveFC

open Analysis.Langlands

open Sites Forms Pairing HeckeLFunctions Lift Product

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    {L : T.Level} [L.CompactLaws] [Points B.k] {H : Harmonic L.ground.K}
    {m : Metering (L.kit H)} {o : L.ground.Retained}
    (s : L.CurveFC m o)

include s

theorem compares :
    (L.game.cSetup true L.score o).Compare (L.game.xSetup L.score o)
      (L.game.enter true) .id :=
  s.plays.curve.setup.direct true o

theorem transport : (L.cBase m o).Transports (L.xBase m o) s.compares (.id _ _) :=
  s.plays.leaves.direct.pre _ _ _ (fun _ => rfl)

theorem enter_forms (v) :
    s.compares.mapping.gpull (s.solo.forms v) = s.stack.solo.forms v :=
  s.transport.forms v

variable [HaveOmega B.k]

/-- Comparison of extensions. -/
def comparison := have := s.solo.good; have := s.stack.solo.good; s.compares.cmp

theorem enter_base (x) :
    s.comparison.onB.sections (s.solo.includeB x) = s.stack.solo.includeB x := by
  have h := s.transport.tensor s.solo.ready.choose_spec s.stack.solo.ready.choose_spec x.1
  rw [PSquare.map_id] at h
  exact Γₘ.ext fun X => Subtype.ext (Prod.ext (congrArg (Γₘ.eval X) h) rfl)

theorem enter_lift (x) :
    s.comparison.onC.sections (s.solo.planeLift x) = s.stack.solo.planeLift x := by
  have h := s.transport.emit (s.solo.mem_domain.mpr x.property)
  rw [PSquare.map_id] at h
  exact Γₘ.ext fun X => Subtype.ext (Prod.ext
    (congrArg Subtype.val (congrArg (Γₘ.eval X) (s.enter_base x.val)))
    (congrArg (Γₘ.eval X) h))

set_option backward.isDefEq.respectTransparency.types false in
omit s [L.CompactLaws] [Points B.k] [HaveOmega B.k] in
theorem site_maps (L : T.Level) (r) (c) :
    IsSiteMap (L.game.enter r) ∧ IsSiteMap ((L.game.curve r).quot c) :=
  ⟨inferInstance,inferInstance⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CurveFC
