module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrizePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# The marker as a state salary

`reward` gives an unscaled marker charge (used by `Station.price`, `Station.priceY`).
Here we connect it to `rankSalary`, assuming the local `Denom` policy.
One use is proving decay estimates for
the marker via the estimate for general salaries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space TraceCharge Moray

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}

lemma flare_mid {q : Nat.Primes} {l : S.Scope q} {g : Rise l Unit} (s : Salon g) :
    s.flare.m = mid S := by
  have h : (g.shape g.base).dim = S.clock.totalDim := by simpa using g.dim g.base
  have := s.flare.dim
  unfold mid
  omega

variable
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  {I : Type} {U : UFrame I} {H : Station W U} {D : Daylight S} {r : Reservoir} {c : Census}

/-- To apply a hypothesis quantified over `Top`, it's enough at a site
to have a `Caliber`. -/
lemma Station.Site.top (site : H.Site D r) (k : Caliber H.g c) : H.Top c k.d k.k := by
  have g := site.gate_side true
  exact ⟨site.viable, (site.rank_side true).toOnDeck.sub, g.valid.ordinary, g.slots, g.pins,
    k.cut, k.cut.fits, k.accept⟩

variable [HaveLocale] [W.Installed] [Payroll W]
  {s : Siting W}
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}

/-- Identify the reward in a salon with a state salary. -/
lemma reward_eq_rankSalary_mark (denom : Denom c s) (k : Caliber s.g c)
    (salon : Salon s.g) (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
    (mode : Seal.Mode) (f : S.FanMap) :
    reward s.P salon (beta s.g) s.G s.j k.k mode b w i f =
      rankSalary s k mode b w i _ (mark s.g salon.flare.made (fanChip f s.P.l)) := by
  unfold reward
  rw [flare_mid]
  exact (denom.rank_mark k mode far fit _ _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
