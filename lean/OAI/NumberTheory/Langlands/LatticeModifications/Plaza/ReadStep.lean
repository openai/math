module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bud
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Record decoding through the two Shape steps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Filter

open ArithmeticIntersections Arith Supply Solo Wall DG Emission
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [Db.Law] {W : Palace S}

variable {r : Reservoir} {D : Daylight S}

variable {I : Type} {U : UFrame I} {H : Station W U}

namespace Station

variable (H)

abbrev readCat (c : Seal.Mode) := ((H.star.years I).venue U c H.G H.recd).C

lemma decode_bud {F} (R : Single.Rose H.θ H.G F)
    {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
    {e' : (H.bud R).spool} {y' : (H.bud R).Y c e'}
    {p Ω L} :
    (H.bud R).Decode D r p y' ψ Ω L ↔ H.Decode D r p y ψ Ω L :=
  Iff.rfl

lemma heard_bud {F} (R : Single.Rose H.θ H.G F)
    {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
    {e' : (H.bud R).spool} {y' : (H.bud R).Y c e'} :
    (H.bud R).baseline y' ψ = H.baseline y ψ ∧
    ∀ p, ((H.bud R).Clear D r false p ↔ H.Clear D r false p) ∧
      ∀ b d t, ((H.bud R).Heard p y' ψ b d t ↔ H.Heard p y ψ b d t) :=
  ⟨rfl, fun _ => ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩⟩

abbrev readFrom (i : (H.P.seat.script.theme I).Pad U)
    (q : Cuisine.Recipe U ((H.P.seat.years I).lamp i.data) (Anchor.Plaque S)) : Station W U :=
  { H with i := i, r := q }

abbrev readAlong (i) (c) :=
  (bareDepot W.bg.N.op c).walk (H.P.seat.years I) (H.p.patch I) H.G H.P.face i H.i

end Station

structure ReadStep (W : Palace S) (r : Reservoir) (D : Daylight S) : Prop where
  decode_repad {I : Type} {U : UFrame I} {H : Station W U}
      {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
      {i q} {e' : (H.readFrom i q).spool} {y' : (H.readFrom i q).Y c e'}
      {p Ω L} :
    H.Site D r → (H.readFrom i q).Site D r → i.tempo ≤ H.i.tempo →
    c.up → IsCharge (C := (H.readCat c).triCat) ψ →
    ((H.readFrom i q).Decode D r p y' ((H.readAlong i c).pull ψ) Ω L ↔
      H.Decode D r p y ψ Ω L)
  heard_repad {I : Type} {U : UFrame I} {H : Station W U}
      {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
      {i q} {e' : (H.readFrom i q).spool} {y' : (H.readFrom i q).Y c e'} :
    H.Site D r → (H.readFrom i q).Site D r → i.tempo ≤ H.i.tempo →
    c.up → IsCharge (C := (H.readCat c).triCat) ψ →
    (H.readFrom i q).baseline y' ((H.readAlong i c).pull ψ) = H.baseline y ψ ∧
    ∀ p, ((H.readFrom i q).Clear D r false p ↔ H.Clear D r false p) ∧
      (H.Clear D r false p → ∀ b d t,
        ((H.readFrom i q).Heard p y' ((H.readAlong i c).pull ψ) b d t ↔
          H.Heard p y ψ b d t))

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
