module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Counter
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults

/-!
# The arena of a rider

No Spark yet: the perspective to large depth, priced by a Legend.
Nonempty mask entails the epoch hypothesis; here we include it without regard
to the empty case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Supply

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

structure Ride (H : Fleet R p) (fit : l.Quake → Prop) where
  y : ℕ → S.QuakeShape
  I : Type
  U : UFrame I
  [ci : U.CI]
  C : I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [tau : ∀ i, TauDepth (C i)]
  [meas : ∀ i, Measured (C i)]
  [complete : ∀ i, LengthComplete (C i)]
  [core : ∀ i, LocalCore (C i)]
  [sem : ∀ i, SemTensor (C i)]
  [tail : ∀ i, TailTensor (C i)]
  [star : ∀ i, StarTensor (C i)]
  [window : ∀ i, WindowTensor (C i)]
  q : ∀ i, Vocalist R p (C i)
  member : ∀ i, H.Member (q i)
  f : Face
  T : I → Terrain l y
  t : Terrain l y
  z : I → Badge → ℕ
  mask : Badges
  climate : Terrain.Climate U f T t
  fits : ∀ j ∈ f.slots, fit (t.venue.quake j)
  valid : Terrain.On U f mask z
  v : Viewport U
  width : ∀ i, v.width i = 1

namespace Ride

attribute [instance] ci abel tau meas complete core sem tail star window

variable {H : Fleet R p} {fit : l.Quake → Prop} (d : Ride H fit)

instance (i : d.I) : Subsingleton (Eval (d.C i)) :=
  (d.member i).scalar

abbrev r := Terrain.land d.T d.t d.z
abbrev cap := d.r.capsule (fun i => (d.q i).vox) (H.gears S.chassis) ⊤
abbrev ok := Spark.Listed d.mask
abbrev box [Serre.Available.{0}] :=
  d.r.counter d.q (H.gears S.chassis) ⊤ d.v

lemma station : d.r.Valid d.U d.mask := d.climate.valid d.valid

lemma fitOn (j) (h : j ∈ d.mask.slots) : fit (d.r.v0.quake j) :=
  d.fits _ (d.valid.slots h)

end Ride
end OAI.NumberTheory.Langlands.LatticeModifications
