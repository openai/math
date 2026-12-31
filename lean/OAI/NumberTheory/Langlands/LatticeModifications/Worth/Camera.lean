module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial

/-!
# Upper price of a joint binary link

Over station data (not necessarily terrain-normalized).
Only the limiting quake has to fix the spire shape and tags. In the
index family we need the two quakes to be equal, not constant.

Width room here is specified by a strict rent test on the total lengths.
Directions are rational. The estimate is a displacement rank bound
(all prefix secants). To assemble a pressure bound through a range
of apertures one can then integrate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter ClockData ClockData.PeakWidth

variable [GenericKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {K : LabelKit} {R : RateAtlas K}

structure Camera (H : Fleet R p) (l : S.Scope p) : Prop where
  reel {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
      (T : H.Round I) {v : Viewport U} (one : ∀ i, v.width i = 1)
      {A} (valid : r.Valid U A) (hv : T.Valid r U A)
      (ok : ∀ z ∈ A.slots, (r.v0.quake z).InSeason) :
    ∀ x y w t Ω j, (T.cap r A).HasReel hv v (r.Home U A) x y w t Ω j
  bound {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
      (T : H.Round I) {v : Viewport U} (one : ∀ i, v.width i = 1)
      {A} (valid : r.Valid U A) (hv : T.Valid r U A)
      (ok : ∀ z ∈ A.slots, (r.v0.quake z).InSeason)
      {s : Spire l} (sane : s.Sane) (stay : s.Stays r.v0) (slots : A.slots = s.slots)
      (twins : ∀ᶠ i in U.f, (r.v i).quake s.x = (r.v i).quake s.y)
      (rat : s.Rational) {d : PeakRent s} (rent : d.Valid)
      {z} (wide : d.Wide z) (totalEq : total z = S.clock.bleed (r.s0.dab r.x ⊤ A))
      {t} (pos : 0 < t) (Ω : Mask S) (mass : 0 < (Offset.Haar S.n F S.b).real Ω) :
    TailLE ((T.cap r A).reel hv v (r.Home U A) s.x s.y s.w t Ω (ap z * t))
      ⊥ (r.s0.sigma A * (Offset.Haar S.n F S.b).real Ω * raw s.w z)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
