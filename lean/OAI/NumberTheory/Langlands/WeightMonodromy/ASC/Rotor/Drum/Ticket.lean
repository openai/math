module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Link
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Liquid
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Pattern
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPay.Pay

/-! Uncharged loss and primary charge interfaces. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  (d : Drum R K) (h : M.Valid) (L : Attrition R K)

/-- The raw cost of winding the markers before patching. -/
def raw {A : Alphabet} (x : K.G → S.Flag A) : EReal :=
  -(d.shell M A).d (d.link h x)

/-- Uncharged slot loss on static markers, and its cancellation against
height modulo the scalar energy (loss on synchronous ages). -/
structure Calm (c C : ℝ) : Prop where
  scalar : d.Scalar L c
  melt (A : Alphabet) : Melt d.w c (d.leak (A := A) h L)
  pad {A B} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) {x} (hx : d.Fits x) :
    d.leak h L (fun g => S.run p (x g)) = d.leak h L x
  price {A} {x : K.G → S.Flag A} (hx : d.Fits x)
      (law : ∀ g i, (x g).law = (x i).law) (i : K.G) :
    d.raw h x ≤ ((C * (d.I.lower * d.w^2) + c * (x i).pair (x i) - d.leak h L x : ℝ) : EReal)

/-- Charges parametrized by the port carrying the hot marker. -/
abbrev Fee (d : Drum R K) (M : Mount S R) (H : Alphabet) :=
  ∀ {A}, _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A → (d.shell M A).Cut → ℝ

/-- Charge is stable on padded markers; it has controlled modularity
defect so adding it to the slot loss still gives a supermodular value. -/
structure Consistent {H : Alphabet} (J : d.Fee M H) : Prop where
  pad {A B} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A) (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) {x} (hx : d.Fits x) :
    J (p.trans f) (d.link h (fun g => S.run f (x g))) = J p (d.link h x)
  blend {A} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A) {x y} (hx : d.Fits x) (hy : d.Fits y) :
    d.cash h L (J p) x + d.cash h L (J p) y ≤
      d.cash h L (J p) (x ⊓ y) + d.cash h L (J p) (x ⊔ y)

variable {I : Type} [Finite I] (r : Recipe K.G I) (C : Climate S)

/-- The hot port on the core (on the full marker it is `r.hot`). -/
abbrev core (r : Recipe K.G I) : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port r.Hot r.stock.core :=
  .left _ _

/-- Primary fee is nonnegative on k-windings; vanishes on common
carrier cell age tuples. -/
structure Quiet (J : d.Fee M r.Hot) : Prop where
  low (m : Motion d.w) :
    0 ≤ J (core r) (d.link h (fun g => m.run ((r.palette C).k g)))
  common (i : I) (g : K.G) {x} (hx : d.Fits x) :
    J r.hot (d.link h (fun g' => S.run (r.listen i g) (x g'))) = 0

/-- Patched price is at most the raw price minus primary fee plus
the fresh surcharge (negative pairing with the fresh thermal flag). -/
structure Adjust (J : d.Fee M r.Hot) (t : Fork M.r r.stock) (τ : ℝ) : Prop where
  core_le {x : K.G → S.Flag r.stock.core} (hx : d.Fits x) :
    -(d.bundle.tensor t.core).d (d.link h x) ≤
      d.raw h x + ((draft d.I.len x ((C.tag (core r) (-r.theta)).scale τ) -
        J (core r) (d.link h x) : ℝ) : EReal)
  full_le {x : K.G → S.Flag r.stock.full} (hx : d.Fits x) :
    -(d.bundle.tensor t.full).d (d.link h x) ≤
      d.raw h x + ((draft d.I.len x ((C.tag r.hot (-r.theta)).scale τ) -
        J r.hot (d.link h x) : ℝ) : EReal)

/-- Padding preserves raw link prices. -/
def Stable : Prop :=
  ∀ {A B} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : K.G → S.Flag A), d.Fits x →
    d.raw h (fun g => S.run p (x g)) = d.raw h x

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Fee/slot interface to wind on an emitter wire. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

open ArithmeticGeometry.Langlands

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (d : Drum R K) (h : M.Valid) (C : Climate S)
  (p : Nat.Primes) (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (n : ℕ)
  {I : Type} [Finite I] (r : Recipe K.G I)

/-- `a` is for the high-price estimate, `b` the threshold factor, both
uniform. There is no uniform bound on the scalar loss coefficient `c`. -/
def Ticket (t : Fork M.r r.stock) (τ a b : ℝ) : Prop :=
  ∃ (L : Attrition R K) (c : ℝ) (J : d.Fee M r.Hot),
    d.Calm h L c a ∧ d.Consistent h L J ∧
    d.Quiet h r C J ∧ d.Adjust h r C J t τ ∧
    ∀ i : I, WindPay (pattern h C) ρ b p K d.w d.bundle d.slot n (τ * r.theta)
      (hub r) (tip r i) L (J (.left r.Hot (r.Phase i)))

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
