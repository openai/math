module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Attractive
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Decode

/-!
# `Season`: Pair Exchange (§101), fixed station

Core numerical clause of the Era theorem. The statement here is for
a *fixed* station.

* Joint/playable offers, magnetic at every bare appointment on either
  side, and batch accounting.
* X λ can be played (lit!) in every X appointment: here X λ is a BP
  Maker at the normalizing factor `√vol`, with cleared pulse.
* Exchange for such λ against any lit ψ in a Y appointment obeying
  the thrift bound. Decode (e.g. Reader) condition on ψ over the mask.
* `Ω` is the mask in manuscript orientation; Era internally bills the
  inverse mask.
* Equation of complex numbers, no conjugation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]

open Exchange.Glacier

namespace Station

variable {U : UFrame I} (H : Station W U)

open _root_.MeasureTheory

structure Twinkle (c : Seal.Mode) (area : Anchor.Plaque S → ℝ) : Prop where
  spool : Nonempty H.spool
  x (e : H.spool) : Nonempty (H.X c e)
  y (e : H.spool) : Nonempty (H.Y c e)
  plays {e : H.spool} (y : H.Y c e) (x : H.X c e) :
    (H.dealAt area y x).Plays H.bank
  accounts {e : H.spool} (y : H.Y c e) (x : H.X c e) :
    (H.dealAt area y x).batch.Accounts H.bank
  canX {e : H.spool} (x : H.X c e) : Magnetic x
  canY {e : H.spool} (y : H.Y c e) : Magnetic y

variable [VelocityKit.{0}]

abbrev Cast (c : Seal.Mode) (p : H.Pulse) :=
  Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m H.factor

local notation "μ" => Offset.Haar S.n k S.b

structure Season (D : Daylight S) (r : Wall.Reservoir)
    (c : Seal.Mode) (area : Anchor.Plaque S → ℝ)
    (Allows : Anchor.Plaque S → Prop) : Prop extends H.Twinkle c area where
  attractive {e : H.spool} (x : H.X c e) {p : H.Pulse} {χ : x.hall.cat → ℂ} :
    H.Clear D r true p → H.Cast c p χ → Attractive H.bank x χ
  honours [HaveLocale] {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {p : H.Pulse} {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p χ)
    (lit : Deal.Lit H.bank y.hall ψ)
    (fee : Thrift y.O.venue.P H.m (cr ψ))
    (fee' : Thrift y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Decode D r p y ψ Ω L) (yes : Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    (H.dealAt area y x).color H.bank (reverse H.P.l Ω) ψ χ =
      H.κ * ∫ g in E, L g ∂μ

variable {H} {c : Seal.Mode} {D : Daylight S} {r : Wall.Reservoir}
  {area : Anchor.Plaque S → ℝ} {Allows : Anchor.Plaque S → Prop}

lemma Season.lit (s : H.Season D r c area Allows)
    {e : H.spool} (x : H.X c e) {p : H.Pulse} {χ : x.hall.cat → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p χ) :
    Deal.Lit H.bank x.hall χ := by
  obtain ⟨z, hz, _, _, _, _, a, _, fee, good⟩ := s.canX x
  exact ⟨_, good, s.attractive x clear maker z hz a fee⟩

lemma Season.exchange (s : H.Season D r c area Allows) [HaveLocale]
    {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {p : H.Pulse} {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p χ)
    (lit : Deal.Lit H.bank y.hall ψ)
    (fee : Thrift y.O.venue.P H.m (cr ψ))
    (fee' : Thrift y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Reader D r p y ψ Ω L) (yes : Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    (H.dealAt area y x).color H.bank (reverse H.P.l Ω) ψ χ =
      H.κ * ∫ g in E, L g ∂μ :=
  s.honours y x clear maker lit fee fee' reader.decode yes ae

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
