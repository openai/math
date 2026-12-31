module

public import OAI.NumberTheory.Langlands.Arc

/-!
# Aperture law

P8 §72.4 before peeling. API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K)

/-- Laws on apertures, at individual evaluations on retained primes. -/
structure ApertureLaw : Prop where
  /-- Change width via an auxiliary radix. On this aperture it is invertible
  (expressed here as no loss on the full aperture; subcuts follow). -/
  radWin (C) {p q F v w} (hp : p ∈ S.m.retained) (hq : q ∈ S.m.retained)
      (hne : q ≠ p) (ha : Arc K q F) (hv : F.mass ≤ v) (h : v ≤ w) (a b) :
    S.radWin C q v w p a b (S.aper C w p a b F) = S.aper C v p a b F
  /-- Upper bound for disjoint profiles, including multi-pitch. -/
  upper (C) {w p} {F G : Profile K.G} (hp : p ∈ S.m.retained)
      (hd : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0)
      (hw : F.mass + G.mass ≤ w) (a b) (e : S.P.Eval p) :
    e.elength (S.lens C w p a b F G) ≤
      (∑' j : ℤ, S.contact p j e F G) * C.rank
  /-- Single-pitch crossing. -/
  cross (C) {w p j F G} (hp : p ∈ S.m.retained) (h : Twin K p j F G)
      (hw : F.mass + G.mass ≤ w) {a b} {e : S.P.Eval p}
      (hd : S.Cross p j e F G (b-a)) :
    e.ele (S.aper C w p a b F) (S.aper C w p a b G)
  /-- Single-pitch lens length. -/
  lens (C) {w p j F G} (hp : p ∈ S.m.retained) (h : Twin K p j F G)
      (hw : F.mass + G.mass ≤ w) {a b} {e : S.P.Eval p}
      (hd : S.Tall p j e F G (b-a)) :
    e.elength (S.lens C w p a b F G) = S.contact p j e F G * C.rank

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
