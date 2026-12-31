module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Activation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck

/-!
# Raw envelopes

Intermediate properties for deriving pressure. A negative envelope traces
the response exactly on each slot and interpolates the ranks of
the reads along the entire regime of narrow widths. Positive activation
incurs a little more cost; here we give just the inequality on potential
witnessed by a positive envelope (for other properties, see also `SideDeck.Mantle`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual

variable {K : Sky} {S : Static}

namespace Surface

variable (F : Surface K S)

/-- First properties of the response: all fields of `ResponseLaw`
through `cross` inclusive. -/
structure IgniteLaw : Prop where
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

end Surface

namespace Deck

variable {R : Arith} {k : Seat R K} {b : MountOp S R} {F : Surface K S}
variable (D : Deck k b F)
variable {L : Shape K} {A : Alphabet}

/-- Negative envelope: exact containment at all thresholds. Use the
version of the optimizer that gives the left-continuous level (largest
optimizer, in emitter order). `t` is the *normalized* threshold. -/
structure Negative (x : (F.slot L).Cut A) where
  /-- Read at all widths. -/
  stamp : k.Ink (b.r.tile A)
  wide {w} (hw : L.mass < w) : stamp w = (D L.side).read x w
  stamp_rad (p) {v w} (h : 0 < v) (h' : v ≤ w) :
    k.rad (b.r.tile A) p v w (stamp w) = stamp v
  /-- Rank has supporting line with slope rk(level t) at t (in width units). -/
  stamp_bound {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {w} (hw : 0 < w) :
    rk (stamp w) ≤ rk (stamp (t * L.mass)) + (w - t * L.mass) * rk ((F.resp x).ge t)
  /-- Negative envelope at level t and width w. -/
  j (t : ℝ) : k.Ink (b.r.tile A)
  stamp_le {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {w} (hw : t * L.mass ≤ w) :
    stamp w ≤ j t w
  eq_stamp {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    j t (t * L.mass) = stamp (t * L.mass)
  j_rad (p) {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {v w} (hv : t * L.mass ≤ v) (h : v ≤ w) :
    k.rad (b.r.tile A) p v w (j t w) ≤ j t v

  meet {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (X : Shape K) (ha : L.Apart X) {w}
      (hw : t * L.mass + L.side.mass X.thick ≤ w) :
    j t w ⊓ (D L.side).read (⊤ : (F.slot X).Cut A) w =
      (D L.side).read ((F.reply X x).ge t) w
  rk_j {t} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {w} (hw : t * L.mass ≤ w) :
    rk (j t w) = L.mass * (rk x - (F.resp x).pair (Score2.ind ((F.resp x).ge t))) +
      w * rk ((F.resp x).ge t)

/-- Both envelope properties. -/
structure Envelopes : Prop where
  negative {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (he : F.fuel x ≤ ε) :
    Nonempty (D.Negative x)
  potential {L : Shape K} (h : L.Active) {A} (x : (F.slot L).Cut A)
      (ε : ℝ) (he : F.fuel x ≤ ε)
      (X : Shape K) (hx : X.Regular) (hs : X.side = L.side.flip)
      (ha : L.Apart X) (z : (F.slot X).Cut A)
      {w} (hw : X.mass + L.otherMass < w) :
    let u := (D X.side).read x w
    let v := (D X.side).read z w
    k.ht (b.r.tile A) w u ≤ k.ht (b.r.tile A) w (u ⊔ v) +
      ↑(L.mass * X.mass * (F.reply X x).pair (Score2.ind z) + ε : ℝ)

end Deck
end OAI.NumberTheory.Langlands.GaloisReciprocity
