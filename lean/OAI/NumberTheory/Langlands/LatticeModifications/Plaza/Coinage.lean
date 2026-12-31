module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves

/-!
# Foreign currency during an exchange season

A criterion at one station, toward Exchange. Some points to watch:

* Same charges and record readings.
* No need for `Deal.Lit` on Y at the station; instead, pin a pairing via the
  prescribed grids and gauges; real and imaginary parts may be on
  different grids.
* `accounts`: `Good` and `Accounts` at the ledger.
  So in particular one can read pairing values via measurements.
* `Foreign` does not promise you can always apply this criterion.
  In particular we need the analogue of Lit on the gauge side for
  the marker charge too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Borealis Currency
open DG _root_.MeasureTheory
open scoped Ac

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]

namespace Station

variable {W : Palace S} {I : Type} {U : UFrame I} (H : Station W U)

local notation "μ" => Offset.Haar S.n k S.b

structure Coinage (D : Daylight S) (r : Wall.Reservoir)
    (c : Seal.Mode) (C : Worth.Patch S) (p : H.Pulse) : Prop where
  issued : (H.sky c C D r p).Issued
  real {χ} : H.Cast c p χ → ci χ = 0
  accounts {e : H.spool} (x : H.X c e) (y : H.Y c e)
    (u : (H.table c C).XP e (H.toPulse c C p))
    {R : Ac.{0}} [Tensor R] [Abel R] [Measured R] [TensorMeasured R]
    {t : Tax R (H.star.A U)}
    {s : Pocketlet (U.store fun _ => H.star.T) (H.star.zone U)}
    (l : (H.table c C).Till x y u t s)
    (valid : (H.table c C).TollGood x y u l) :
    l.ordinary.Good l.bank ∧ l.ordinary.Accounts l.bank
  honours [HaveLocale] {e : H.spool} (x : H.X c e) (y : H.Y c e)
    (u : (H.table c C).XP e (H.toPulse c C p))
    {R : Ac.{0}} [Tensor R] [Abel R] [Measured R] [TensorMeasured R]
    {t : Tax R (H.star.A U)}
    {s : Pocketlet (U.store fun _ => H.star.T) (H.star.zone U)}
    (l : (H.table c C).Till x y u t s)
    {χ : x.hall.cat → ℂ} {ψ : y.hall.cat → ℂ}
    (maker : H.Cast c p χ) (engraved : (H.table c C).Engraved x y u l)
    (lit : l.LitX (cr χ))
    (re : l.LitY (cr ψ)) (im : l.LitY (ci ψ))
    (fee : Thrift y.O.venue.P H.m (cr ψ))
    (fee' : Thrift y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Decode D r p y ψ Ω L) (yes : C.Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    l.ordinary.ink l.bank (reverse H.P.l Ω) χ ψ =
      H.κ * ∫ g in E, L g ∂μ

end Station

def Foreign (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S} {c : Seal.Mode},
    H.Serves D r C → c.up → ∀ p, H.Clear D r true p → H.Coinage D r c C p

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
