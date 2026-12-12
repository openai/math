module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Walk
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkGaussET
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Deep.Artin.EB
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp

/-!
# Scalar reading

Expand integral scalar functions of the étale class (torsion
coefficients) in Laurent series at the cusp. We seek readings with
agreements at complex and Gauss parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

open AlgebraicGeometry Betti Deep
open scoped LaurentSeries

variable (S : Stage)

/-- A scalar function of étale classes, over the ordinary locus. -/
structure EtScalar (n : ℕ) where
  val {A : Type} [CommRing A] [Algebra ℚ A] (x : A) (hx : S.On x)
      (y : (S.atPt x).Het (ZMod n) S.r) : A
  natural {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
      {x : A} (hx : S.On x) {x' : B} (hx' : S.On x')
      (f : A →+* B) (e : f x = x') (y : (S.atPt x).Het (ZMod n) S.r) :
    f (val x hx y) = val x' hx' ((S.change f e).pullHet (ZMod n) S.r y)
  integral {A : Type} [CommRing A] [Algebra ℚ A] (x : A) (hx : S.On x)
      (y : (S.atPt x).Het (ZMod n) S.r) : (S.ev x hx).IsIntegralElem (val x hx y)

/-- Formal witness to a Laurent expansion value, by evaluation of the scalar. -/
structure EtSeed (n : ℕ) where
  K : Type
  [field : Field K]
  [algebra : Algebra ℚ K]
  x : K
  on : S.On x
  i : ℚ⸨X⸩ →+* K
  comm (r : S.R) : i (algebraMap S.R ℚ⸨X⸩ r) = S.ev x on r
  y : (S.atPt x).Het (ZMod n) S.r

attribute [instance] EtSeed.field EtSeed.algebra

attribute [local instance] gaussFact

lemma on_Xc (p : ℕ) [Fact p.Prime] : S.On (PX.Xc p) :=
  PX.good S.C.line (PX.transcendental_Xc p)

variable {S} {n : ℕ}

/-- A Laurent expansion of a scalar satisfies agreement on a punctured
disk (analytic evaluation at some étale class matching the transported
Betti beacon class). -/
def ScalarArch (f : S.EtScalar n) (s : ℚ⸨X⸩) : Prop :=
  ∀ [StiffGeometry] {v : S.hereB ℤ}, S.IsBeacon v →
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : S.base.plane, ‖(z:ℂ)‖ < δ →
      ∀ γ : Path S.base.anchor z, S.base.InCusp γ →
        ∃ y : (S.atPt (z:ℂ)).Het (ZMod n) S.r,
          (S.atPt _).EB (Sp.pt (RingHom.id ℂ)) _ _ y =
            (S.atPt _).postS _ _ (Int.castAddHom _) (S.walk ℤ _ _ rfl (.mk γ) v) ∧
          HasSum (fun l : ℤ => (s.coeff l : ℂ) * (z:ℂ) ^ l) (f.val _ (S.on_complex z) y)

structure ScalarReading (p : Nat.Primes) (v : S.EtSeed n) (f : S.EtScalar n)
    (s : ℚ⸨X⸩) : Prop where
  formal : v.i s = f.val v.x v.on v.y
  arch : ScalarArch f s
  denom : LaurentSeries.HasDenom s
  decays : PX.Decays p.val s
  gauss (M : Beacon.Model S.beacon p) :
    algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val s) =
      f.val _ (S.on_Xc p.val) (S.gaussClass M (ZMod n))

class GaussProjection : Prop where
  proj (S : Stage) {p : Nat.Primes} (M : Beacon.Model S.beacon p) :
    S.ProjectsGauss M (S.gaussET M)

lemma ScalarReading.gaussET [GaussProjection] {p : Nat.Primes}
    {v : S.EtSeed (p.val ^ n)} {f : S.EtScalar (p.val ^ n)} {s : ℚ⸨X⸩}
    (h : ScalarReading p v f s) (M : Beacon.Model S.beacon p) :
    algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val s) =
      f.val _ (S.on_Xc p.val)
        (((S.atPt _).etTower p.val S.r).proj n (S.gaussET M)) := by
  rw [GaussProjection.proj S M n]
  exact h.gauss M

/-- Scalar reading result. -/
class EtScalarMarker : Prop where
  exists_seed (S : Stage) (p : Nat.Primes) (h : S.Fortified p) (n : ℕ) [NeZero n] :
    ∃ v : S.EtSeed n, ∀ f : S.EtScalar n, ∃ s, ScalarReading p v f s

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
