module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Pressure from a cut

Specification of response and pressure inequalities (P8 §§72.6–8).

Normalize the response to [0,1]. We use a deliberately roomy charge
`fuel` for activation (slot fee + product of the two masses), so we don't
have to distinguish the two flavors of edge-of-broad cost. All inequalities
are written assuming a real upper bound on the fuel, leaving target test fees
in EReal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static} {ι : Type*}

/-- An activation slot. -/
structure Shape.Active (L : Shape K) : Prop where
  reg : L.Regular
  pos : 0 < L.mass

/-- We can use several shots at once, but at most one per prime. -/
structure Shot.Spray (D : ι → Shot) (K : Sky) : Prop where
  valid (i) : (D i).Valid K
  inj : Function.Injective (fun i => (D i).p)

namespace Surface

variable (F : Surface K S)
variable {L : Shape K} {A : Alphabet}

/-- Charge for activation. -/
def fuel (x : (F.slot L).Cut A) : EReal :=
  (F.fee L).bill x + ↑(L.mass * L.otherMass : ℝ)

/-- Response to activation, as seen in another slot. -/
def reply (X : Shape K) (x : (F.slot L).Cut A) : (F.slot X).Flag A :=
  (F.reduce X).flag (F.resp x)

/-- Handy common bound, in absolute units.

If L low, write c=L.mass, s=ν(X), r=μ(X). Then this bound is
width × (E(X)+cs) + (1+r/c)ε.
-/
def allowance (L X : Shape K) (ε width : ℝ) : ℝ :=
  width * (X.energy + L.mass * L.side.flip.mass X.thick) +
    (1 + L.side.mass X.thick / L.mass) * ε

/-- Disagreement in lens d₁ on a range of levels. -/
def mismatch (d : Shot) (X Y : Shape K) (x : (F.slot L).Cut A) (a b : ℝ) : ℝ :=
  let clip (G : (F.lens d X Y).screen.Flag A) := G ⊓ Score2.constant b ⊔ Score2.constant a
  d.area X Y * (clip ((F.left d X Y).flag (F.reply X x))).d1
    (clip ((F.right d X Y).flag (F.reply Y x)))

/-- Law for the response to cutting L. -/
structure ResponseLaw : Prop where
  range_resp {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A) :
    (F.resp x).InRange 0 1
  mean_resp {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A) :
    (F.resp x).mean = rk x
  resp_mono {L : Shape K} (h : L.Active) {A} :
    Monotone (fun x : (F.slot L).Cut A => F.resp x)
  resp_into {L X : Shape K} (h : L.Active) (hX : X.Active)
      (m : L.Starts X) (s : L.side = X.side) {A} (x : (F.slot L).Cut A) :
    F.resp (F.into m x) = (F.resp x).scale (L.mass / X.mass)
  resp_push {L : Shape K} (h : L.Active) {A B} (p : Port A B)
      (x : (F.slot L).Cut A) :
    F.resp ((F.slot L).push p x) = F.board.run p (F.resp x)
  /-- Surface support. -/
  support {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (Z : F.board.Flag A) (hz : Z.Bounded) :
    (↑((Score2.ind x).pair ((F.reduce L).flag Z)) : EReal) ≤
      ↑((F.resp x).pair Z) + ↑(L.mass⁻¹ : ℝ) * (F.cost L.side).pay Z
  support_eq {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A) :
    (↑((Score2.ind x).pair (F.reply L x)) : EReal) =
      ↑((F.resp x).pair (F.resp x)) + ↑(L.mass⁻¹ : ℝ) * (F.cost L.side).pay (F.resp x)

  /-- Cross fee. -/
  cross {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (hε : F.fuel x ≤ ε) :
    (F.cost L.side.flip).pay (F.resp x) ≤ ↑(ε / L.mass : ℝ)
  /-- Fee in a target slot (also long targets). -/
  pay_reply {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (hε : F.fuel x ≤ ε)
      (X : Shape K) (hr : X.Regular) (ha : L.Apart X) :
    (F.fee X).pay (F.reply X x) ≤ ↑(allowance L X ε 1)
  matching {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (hε : F.fuel x ≤ ε)
      {ι : Type} [Fintype ι] (D : ι → Shot) (X : Shape K) (Y : ι → Shape K)
      (hd : Shot.Star D X Y) (hr : X.Regular) (ha : L.Apart X)
      (hr' : ∀ i, (Y i).Regular) (ha' : ∀ i, L.Apart (Y i))
      (a b : ℝ) (ha0 : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∑ i, F.mismatch (D i) X (Y i) x a b ≤ 2 * allowance L X ε (b-a)

/-- Pair the input cut on L against a flag on X via shots D,
using a partition of L into short pieces Y. -/
def pulse [Fintype ι] {κ : Type*} [Fintype κ]
    (D : ι → Shot) {Y : κ → Shape K} (m : L.Partition Y)
    (x : (F.slot L).Cut A) {X} (Z : (F.slot X).Flag A) : ℝ :=
  ∑ j, ∑ i, (D i).area (Y j) X *
    (Score2.ind ((F.left (D i) (Y j) X).cut ((F.proj m j).cut x))).pair
      ((F.right (D i) (Y j) X).flag Z)

/-- Pressure of a cut at a target. Upper part integrates testing
at the levels of the reply itself. -/
structure PressureLaw : Prop where
  pressure {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (hε : F.fuel x ≤ ε)
      (X : Shape K) (hs : X.side = L.side.flip) (hr : X.Regular)
      (ha : L.Apart X) (hx : X.Short)
      {ι : Type} [Fintype ι] (D : ι → Shot) (hd : Shot.Spray D K)
      {κ : Type} [Fintype κ] (Y : κ → Shape K) (m : L.Partition Y)
      (hyr : ∀ i, (Y i).Regular) (hy : ∀ i, (Y i).Short) :
    let c := L.mass
    let d := L.otherMass
    let s := X.mass
    let r := X.otherMass
    let pulse := fun Z : (F.slot X).Flag A => F.pulse D m x Z
    let R := F.reply X x
    (∀ Z : (F.slot X).Flag A, Z.InRange 0 1 →
      (↑(pulse Z) : EReal) ≤ (F.fee X).pay Z +
        ↑(c * s * R.pair Z + ε + (s+d)*r : ℝ)) ∧
    ((F.fee X).pay R + ↑(c * s * R.pair R : ℝ) ≤
      ↑(pulse R + X.energy + (c * s * rk x - pulse (Score2.constant 1)) +
        (1+r/c) * ε : ℝ))

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
