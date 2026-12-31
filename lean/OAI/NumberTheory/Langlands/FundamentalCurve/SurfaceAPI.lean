module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-! # Untwisted surface geometry — API -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Choices compatible between the unary resolution and active product resolutions. -/
structure Tower.Atlas.Simultaneous
    [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
    (p q : Nat.Primes) (a : A.Cohom T.unarySeat) : Prop where
  unary : a.Geometry p q
  surface : ∀ {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid],
    Tower.Surface p q a (e.res false).toArithModel y

class SurfaceAPI : Prop where
  simultaneous [Serre.Available.{0}]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid] [A.Unit]
    {p q : Nat.Primes} (hne : p ≠ q) :
    ∃ a : A.Cohom T.unarySeat, Tower.Atlas.Simultaneous p q a

theorem Tower.Atlas.exists_simultaneous [SurfaceAPI] [Serre.Available.{0}]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid] [A.Unit]
    {p q : Nat.Primes} (hne : p ≠ q) :
    ∃ a : A.Cohom T.unarySeat, Tower.Atlas.Simultaneous p q a :=
  SurfaceAPI.simultaneous A hne

end OAI.NumberTheory.Langlands.FundamentalCurve
