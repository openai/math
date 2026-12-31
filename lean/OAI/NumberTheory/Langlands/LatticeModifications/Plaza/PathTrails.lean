module

public import OAI.NumberTheory.Langlands.LatticeModifications.PathCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Hero

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis
open Exchange.Glacier DG _root_.MeasureTheory Currency

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law] [HaveLocale]
  {W : Palace S}

namespace Station

variable {I : Type} {U : UFrame I} (H : Station W U) (D : Daylight S) (r : Wall.Reservoir)
  {c : Seal.Mode} (C : Worth.Patch S) {e : H.spool} (X : H.X c e) (Y : H.Y c e)

structure OnTrail (d : Deal Y.hall X.hall (Anchor.Plaque S)) : Prop where
  play : d.Plays H.bank
  path (Ω) : ∃ b, Currency.Path X Y d Ω b
  cross {χ ψ χ' ψ'} :
    Payment X Y d χ ψ → Payment X Y d χ' ψ' → Payment X Y d χ ψ'
  honours {p : H.Pulse} {ψ : Y.hall.cat → ℂ} {χ : X.hall.cat → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p χ)
    (pay : Payment X Y d χ ψ)
    (fee : Thrift Y.O.venue.P H.m (cr ψ))
    (fee' : Thrift Y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Decode D r p Y ψ Ω L) (yes : C.Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[(Offset.Haar S.n k S.b)] (Ω : Set (Offset S.n k)))
    {b} (hb : Currency.Path X Y d (reverse H.P.l Ω) b) :
    b χ ψ = H.κ * ∫ g in E, L g ∂(Offset.Haar S.n k S.b)

abbrev Trails : Prop :=
  H.OnTrail D r C X Y (H.dealAt C.area Y X)

abbrev CutTrails (Ω : Anchor.Plaque S) : Prop :=
  H.OnTrail D r (some Ω) X Y ((H.dealAt C.area Y X).cut Ω)

/-- Auxiliary, to transport when changing the recipe field of a station. -/
theorem trail_rebind {d : Deal Y.hall X.hall (Anchor.Plaque S)} (r') :
    ({ H with r := r' }).OnTrail D r C X Y d → H.OnTrail D r C X Y d :=
  fun t => ⟨t.play, t.path, @t.cross, @t.honours⟩

end Station

def PathLaw (W : Palace S) (D : Daylight S) (r : Wall.Reservoir) : Prop :=
  ∀ {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S} {c : Seal.Mode},
    H.Serves D r C → c.up → ∀ {e : H.spool} (X : H.X c e) (Y : H.Y c e),
      H.Trails D r C X Y ∧
      ∀ Ω, C.Allows Ω → H.CutTrails D r C X Y Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
