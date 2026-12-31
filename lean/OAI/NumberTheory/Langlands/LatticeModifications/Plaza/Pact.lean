module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Priest
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Maker

/-!
# Pair Exchange (numerical law)

The main Equation claim:

    ExchangeLaw.exchange

in Premium (rich palette on X) case. And Season law for general Serving cases,
through Hero.

This file gives a compact confirmation of this equation on issued systems.
It's simply a matter of instantiation; the warrants being used are a
collection of claims packaged as `ExchangeLaw` (Era numerical rules),
to hold in a common deployment.

We also need guarantees of joint applicability
of the different claims that give this meaning.

`Register` to index choices of measurement.
Claim at **all** such choices; availability also.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false


open ArithmeticIntersections Arith Supply Solo Wall Pair Pair.Illum Exchange Exchange.Borealis
open Filigree AG AG.Space _root_.MeasureTheory
open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Reamp.{0}] [Serre.Available.{0}] [Db.Law] [VelocityKit.{0}] [HaveLocale]

/-- The Era claims for numerics and markers, and Era Tier A issuance rule. -/
structure ExchangeLaw (W : Palace S) [W.Installed] [Payroll W]
    (r : Reservoir) (j : Census) (D : Daylight S) : Prop where
  hero : Hero W r D
  prize : Prize W r j D
  priest : Priest W r D

variable {W : Palace S} {I : Type} {U : UFrame I}

/-- A placement for measuring marker charges. -/
structure Register (j : Census) (H : Station W U) where
  d : Diadem H.g
  crown : Crown d
  J : Type
  V : UFrame J
  b : U.Branch V
  w : J → ℝ
  top : H.Top j d crown
  far : b.Far w

variable [W.Installed] [Payroll W] {r : Reservoir} {j : Census} {D : Daylight S}
variable {H : Station W U}

theorem ExchangeLaw.registration (law : ExchangeLaw W r j D) (site : H.Site D r) :
    Nonempty (Register j H) := by
  obtain ⟨d, crown, top⟩ := law.prize.top site
  obtain ⟨J, V, b, w, far⟩ := exists_branch U
  exact ⟨⟨d, crown, J, V, b, w, top, far⟩⟩

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

/-- The charge of the marker in X. -/
def Register.marker (R : Register j H) (c : Seal.Mode) (p : H.Pulse) :=
  H.factor • H.price c p R.b R.w R.d R.crown

variable {C : Worth.Patch S} {c : Seal.Mode}

theorem ExchangeLaw.cast (law : ExchangeLaw W r j D)
    (h : H.Premium D r C) (R : Register j H) {p : H.Pulse} (clear : H.Clear D r true p) :
    H.Cast c p (R.marker c p) :=
  law.prize.maker h clear R.top R.far c H.factor

local notation "μ" => Offset.Haar S.n k S.b

/-- **Pair Exchange**, given the Era rules and at a Premium appointment.

* Systems X,Y and their pairing: Season at these terms,
  see `law.hero`. Then **any** `e`, any choices `X`, `Y`.
* Measure the marked charge (pulse at clearance); placement:
  see `law.registration`. Equation at **any** such placement.
* Any Y charge, at positive qualification and scaled fee;
  with the hypothesized reading over our region.
* `Ω` the region; literally take it or any a.e.-equal set `E`.
-/
theorem ExchangeLaw.exchange (law : ExchangeLaw W r j D)
    (h : H.Premium D r C) (up : c.up)
    {e : H.spool} (X : H.X c e) (Y : H.Y c e)
    (R : Register j H)
    {p : H.Pulse} (clear : H.Clear D r true p)
    (ψ : Y.hall.cat → ℂ) (lit : Deal.Lit H.bank Y.hall ψ)
    (fee : Thrift Y.O.venue.P H.m (cr ψ))
    (fee' : Thrift Y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Decode D r p Y ψ Ω L) (yes : C.Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    (H.dealAt C.area Y X).color H.bank (reverse H.P.l Ω) ψ (R.marker c p) =
      H.κ * ∫ g in E, L g ∂μ :=
  (law.hero h.toServes up).honours Y X clear (law.cast h R clear) lit fee fee' reader yes ae

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
